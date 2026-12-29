"""Tests of Section 5 of the paper: integer capacities and zero transit times. Shares no code with
the Lean model or with check.py. Arrival times are computed layer by layer (load) and, as a check,
by moving all packets step by step (load_steps).

Usage: python3 extensions.py [seconds]
"""
import itertools, random, sys, time


def load(layers, state):
    """Arrival times a[i][p]; layers[i][e] = (transit time >= 0, capacity); state[p][i] = edge."""
    n = len(state)
    a = [[0] * n]
    for i, layer in enumerate(layers):
        b, last = [0] * n, {}
        for p in sorted(range(n), key=lambda p: (a[-1][p], p)):
            e = state[p][i]
            t, used = last.get(e, (-1, 0))  # latest release step of e, and releases in that step
            if a[-1][p] > t:
                t, used = a[-1][p], 0
            if used == layer[e][1]:
                t, used = t + 1, 0
            last[e] = (t, used + 1)
            b[p] = t + layer[e][0]
        a.append(b)
    return a


def load_steps(layers, state):
    """The same by simulating the network. In every time step the layers are handled in order, so a
    packet can pass several edges of transit time 0 in one step."""
    m, n = len(layers), len(state)
    a = [[0] * n] + [[None] * n for _ in layers]
    queues = [[[] for _ in layer] for layer in layers]
    t = 0
    while None in a[m]:
        for i, layer in enumerate(layers):
            for p in range(n):  # smaller numbers first
                if a[i][p] == t:
                    queues[i][state[p][i]].append(p)
            for e, (tau, cap) in enumerate(layer):
                for p in queues[i][e][:cap]:
                    a[i + 1][p] = t + tau
                del queues[i][e][:cap]
        t += 1
    return a


def is_ufr(layers, state):
    """Tries every route of every packet and compares the arrival times at all nodes."""
    a = load(layers, state)
    for p in range(len(state)):
        for alt in itertools.product(*[range(len(l)) for l in layers]):
            b = load(layers, state[:p] + [alt] + state[p + 1:])
            if any(b[i][p] < a[i][p] for i in range(len(a))):
                return False
    return True


def split(layers, state):
    """Replaces an edge of capacity c by c unit edges, used in turn in the order of the queue."""
    a = load(layers, state)
    new_layers, new_state = [], [[] for _ in state]
    for i, layer in enumerate(layers):
        first, new = [], []
        for tau, cap in layer:
            first.append(len(new))
            new += [(tau, 1)] * cap
        new_layers.append(new)
        count = [0] * len(layer)
        for p in sorted(range(len(state)), key=lambda p: (a[i][p], p)):
            e = state[p][i]
            new_state[p].append(first[e] + count[e] % layer[e][1])
            count[e] += 1
    return new_layers, [tuple(s) for s in new_state]


def main():
    zero = [[(0, 1), (0, 1)], [(0, 1), (1, 1)]]
    states = [list(s) for s in itertools.product(itertools.product(range(2), repeat=2), repeat=3)]
    best = min(max(load(zero, s)[2]) for s in states)
    worst = max(max(load(zero, s)[2]) for s in states if is_ufr(zero, s))
    assert (worst, best) == (2, 1)
    print("zero transit times, 3 packets, all states: worst equilibrium", worst, "optimum", best)

    assert all(load(zero, s) == load_steps(zero, s) for s in states)

    rng = random.Random(1)
    for _ in range(20000):
        layers = [[(rng.choice([0, 0, 1, 3]), rng.randint(1, 3)) for _ in range(rng.randint(1, 4))]
                  for _ in range(rng.randint(1, 6))]
        state = [[rng.randrange(len(l)) for l in layers] for _ in range(rng.randint(1, 15))]
        a = load_steps(layers, state)
        shifted = [[(tau + 1, cap) for tau, cap in l] for l in layers]
        assert a == load(layers, state)
        assert load_steps(shifted, state) == [[x + i for x in row] for i, row in enumerate(a)]
    print("20000 random states with many zero transit times: adding 1 to every transit time adds "
          "exactly i to every arrival time at node i")

    end = time.time() + (float(sys.argv[1]) if len(sys.argv) > 1 else 30)
    tested = 0
    while time.time() < end:
        m, low = rng.choice([1, 2, 2, 3]), rng.randint(0, 1)
        layers = [[(rng.randint(low, low + 3), rng.randint(1, 3)) for _ in range(rng.randint(1, 2))]
                  for _ in range(m)]
        routes = list(itertools.product(*[range(len(l)) for l in layers]))
        n = rng.randint(1, 5 if len(routes) <= 4 else 3)
        if len(routes) ** n > 1100:
            continue
        cost = {s: max(load(layers, list(s))[m]) for s in itertools.product(routes, repeat=n)}
        C, state = max((c, s) for s, c in cost.items() if is_ufr(layers, list(s)))
        T, beta = min(cost.values()), (1 - 1 / m) ** m
        unit, copy = split(layers, list(state))
        assert load(unit, copy) == load(layers, list(state)) and is_ufr(unit, copy)
        assert (1 - beta) * C + (m * beta if low else 0) < T + 1 - 1e-9
        tested += 1
    print(tested, "random instances with capacities: the worst equilibrium stays an equilibrium with the "
          "same arrival times, and the bounds hold")


main()
