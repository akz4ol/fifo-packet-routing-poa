"""Independent check of the Lean instances and bounds, by simulating the queues step by step
as in the network-loading procedure of arXiv:2502.04811. Does not share code with the Lean model.

Usage: python3 check.py [seconds]
"""
import itertools, random, sys, time


def load(layers, state):
    """Arrival times a[i][p] at node i; layers[i][e] = transit time; state[p][i] = edge."""
    m, n = len(layers), len(state)
    arr = [[None] * n for _ in range(m + 1)]
    arr[0] = [0] * n
    queue = {}
    due = {0: [(p, 0) for p in range(n)]}
    left, t = n, 0
    while left:
        for p, i in sorted(due.pop(t, [])):  # simultaneous arrivals: smaller index first
            arr[i][p] = t
            if i == m:
                left -= 1
            else:
                queue.setdefault((i, state[p][i]), []).append(p)
        for (i, e), q in queue.items():
            if q:
                p = q.pop(0)
                due.setdefault(t + layers[i][e], []).append((p, i + 1))
        t += 1
    return arr


def greedy(layers, n, rng):
    """A UFR equilibrium: packets choose in index order, random among fastest edges."""
    m = len(layers)
    free = [[0] * len(l) for l in layers]  # first free departure slot
    state, last = [], 0
    for _ in range(n):
        t, path = 0, []
        for i, l in enumerate(layers):
            best = min(max(t, free[i][e]) + l[e] for e in range(len(l)))
            e = rng.choice([e for e in range(len(l)) if max(t, free[i][e]) + l[e] == best])
            free[i][e] = max(t, free[i][e]) + 1
            t = best
            path.append(e)
        state.append(path)
        last = t
    return state, last


def opt(layers, n):
    """Optimal makespan (Proposition 1 of the paper: disjoint shortest paths)."""
    paths = [sum(x) for x in zip(*map(sorted, layers))]
    T = 0
    while sum(max(0, T + 1 - s) for s in paths) < n:
        T += 1
    return T


def deviations_ok(layers, state, alts):
    base = load(layers, state)
    for p, alt in alts:
        new = load(layers, state[:p] + [list(alt)] + state[p + 1:])
        if any(new[i][p] < base[i][p] for i in range(len(layers) + 1)):
            return False
    return True


rng = random.Random(1)
secs = float(sys.argv[1]) if len(sys.argv) > 1 else 40

L2 = [[1] * 5, [1] * 2 + [4] * 3]
S2 = [[p % 5, p % 2] for p in range(11)]
r2 = [p % 2 if p < 8 else p - 6 for p in range(11)]
print("two layers:", max(load(L2, S2)[2]), max(load(L2, [[r, r] for r in r2])[2]), "OPT", opt(L2, 11),
      "| equilibrium, all deviations:",
      deviations_ok(L2, S2, [(p, a) for p in range(11) for a in itertools.product(range(5), repeat=2)]))

L3 = [[1] * 23, [1] * 14 + [3] * 9, [1] * 10 + [3] * 13]
S3 = [[p % 23, p % 14, p % 10] for p in range(71)]
r3 = [p % 10 if p < 50 else 10 + (p - 50) % 4 if p < 62 else p - 48 for p in range(71)]
print("three layers:", max(load(L3, S3)[3]), max(load(L3, [[r] * 3 for r in r3])[3]), "OPT", opt(L3, 71),
      "| equilibrium, 5000 random deviations:",
      deviations_ok(L3, S3, [(rng.randrange(71), [rng.randrange(23) for _ in range(3)]) for _ in range(5000)]))

# The family of the paper: m layers, scale h.
for m, h in [(2, 1), (2, 5), (3, 1), (3, 4), (4, 1)]:
    U = [m ** (m - i) * (m - 1) ** (i - 1) for i in range(1, m + 1)]
    D = [(m - 1) ** (m - i) * m ** (i - 1) * h for i in range(1, m + 1)]
    LF = [[1 if e < u else 1 + d for e in range(U[0])] for u, d in zip(U, D)]
    n = m * U[0] * D[0]
    SF = [[p % u for u in U] for p in range(n)]
    SO = [[e] * m for e in range(U[0]) for _ in range(sum(d for u, d in zip(U, D) if e < u))]
    assert len(SO) == n
    C, T = max(load(LF, SF)[m]), max(load(LF, SO)[m])
    assert C == m ** m * h + m - 1 and T == (m ** m - (m - 1) ** m) * h + m - 1 == opt(LF, n)
    alts = [(rng.randrange(n), [rng.randrange(U[0]) for _ in range(m)]) for _ in range(20)]
    print("family m =", m, "h =", h, "packets", n, "C", C, "T", T, "ratio", round(C / T, 4),
          "| 20 random deviations:", deviations_ok(LF, SF, alts))

t0, runs, worst = time.time(), 0, {}
E = 2.718281828459045
while time.time() - t0 < secs:
    m = rng.randint(1, 7)
    layers = [[rng.choice([1, 1, rng.randint(1, 6)]) for _ in range(rng.randint(1, 5))] for _ in range(m)]
    n = rng.randint(1, 25)
    state, C = greedy(layers, n, rng)
    assert max(load(layers, state)[m]) == C
    T = opt(layers, n)
    random_state = [[rng.randrange(len(l)) for l in layers] for _ in range(n)]
    assert max(load(layers, random_state)[m]) >= T
    assert C <= E / (E - 1) * T
    beta = (1 - 1 / m) ** m
    assert (1 - beta) * C + m * beta < T + 1 + 1e-9
    assert m != 1 or C <= T
    assert m != 2 or 3 * C <= 4 * T + 1
    assert m != 3 or 19 * C <= 27 * T + 2
    worst[m] = max(worst.get(m, 0), C / T)
    runs += 1
print(runs, "random networks, no violation; worst ratio seen by layers:",
      {m: round(w, 3) for m, w in sorted(worst.items())})
