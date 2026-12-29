# The Price of Anarchy of FIFO Packet Routing on Linear Multigraphs

**[Read the preprint (PDF)](preprint.pdf)** · [Preprint DOI](https://doi.org/10.5281/zenodo.25725618) · [Software DOI](https://doi.org/10.5281/zenodo.25765362)

**Anup Kumar** · [ORCID 0009-0006-0409-2784](https://orcid.org/0009-0006-0409-2784) · [Google Scholar](https://scholar.google.com/citations?user=2La1zGoAAAAJ) · [Research homepage](https://akz4ol.github.io/research/)

Packets cross a chain of $m$ junctions. Between two junctions there are parallel roads, each road releases one packet per time step, and every packet takes the fastest route for itself. How much later does the last packet arrive than under central control?

| Layers | 1 | 2 | 3 | $m\ge4$ | any number |
|---|---|---|---|---|---|
| Worst ratio | 1 | 7/5 | 10/7 | $1/(1-(1-1/m)^m)$ | $e/(e-1)\approx1.58$ |

From four layers on, the ratio is approached and not attained. The previous upper bound for every number of layers was 2.

## Start with a concrete example

Take 11 packets and two layers. The first layer has five roads of length 1. The second has two roads of length 1 and three of length 4. If every packet takes its own fastest route, the last one arrives at time 7. With coordination, three packets take the long roads and all have arrived at time 5. This example and the value 7/5 are due to Senge ([arXiv:2612.01141](https://arxiv.org/abs/2612.01141)).

## Check the proofs

You need `elan` (https://github.com/leanprover/elan), `git` and an internet connection. In this folder:

    lake exe cache get      # downloads compiled Mathlib files
    lake build              # checks all proofs
    lake env lean Traffic/AxiomCheck.lean

The last command must list only `propext`, `Classical.choice` and `Quot.sound` for every theorem.
Without the first command, `lake build` also compiles the needed parts of Mathlib, which takes much longer.
The warnings about the module system are harmless.

To judge what is proved, read the definitions in `Traffic/Model.lean` (`Layer`, `dep`, `arr`, `makespan`,
`IsUFR`), for Section 5 also those in `Traffic/Extensions.lean` (`CLayer`, `cdep`, `carr`, `cmakespan`, `CIsUFR`),
and these theorems:

| Theorem | File | Statement |
|---|---|---|
| `dep_ge`, `dep_lt_of_ahead`, `dep_le_or` | `Model.lean` | `dep` is the FIFO rule |
| `layers_bound` | `Exact.lean` | `(1 - b) C + m b < T + 1` with `b = (1 - 1/m)^m` |
| `one_layer`, `poa_two_layers`, `poa_three_layers` | `Main.lean` | `C <= T`, `5 C <= 7 T`, `7 C <= 10 T` |
| `poa_layers` | `Exact.lean` | `C < T / (1 - b)` for `m >= 4` |
| `poa_lt` | `PoA.lean` | `C < e/(e-1) T` for every `m` |
| `two_layers_attained`, `three_layers_attained` | `Instances.lean` | instances with 7 against 5 and 10 against 7 |
| `family`, `ratio_of_lt`, `ratio_of_lt_exp` | `Family.lean`, `PoA.lean` | every smaller ratio is reached |
| `cdep_ge`, `cdep_mono`, `cdep_card_le`, `cdep_le_or` | `Extensions.lean` | `cdep` is the FIFO rule with capacity |
| `cap_layers_bound` and the other `cap_` theorems | `Extensions.lean` | the bounds with integer capacities |
| `zero_layers_bound`, `zero_ratio_two` | `Extensions.lean` | transit times of zero: `(1 - b) C < T + 1`, and 2 against 1 |

## Check without Lean

    python3 search/check.py 30

This simulator shares no code with the proofs. It needs only Python 3. It replays the instances and the
networks from the paper and tests the bounds on random networks for 30 seconds.

    python3 search/extensions.py 30

This tests Section 5 of the paper on small instances, trying all states and all routes.

`sh verify.sh` runs the Lean build, compares the axioms and runs the quick Python check.

## Questions and corrections

Please [open an issue](https://github.com/akz4ol/fifo-packet-routing-poa/issues) with a network that contradicts a bound, a gap in the model, or earlier work that contains one of the results.

## AI assistance

The mathematics, the Lean code, the programs and the text were produced by Claude, an AI model by Anthropic, at the request of the author. The results are not peer reviewed.

## Citation and licences

Kumar, Anup (2026). *The Price of Anarchy of FIFO Packet Routing on Linear Multigraphs* (1.0.0). Zenodo. [doi:10.5281/zenodo.25725618](https://doi.org/10.5281/zenodo.25725618).

The manuscript (`preprint.pdf`, `paper/`) is © 2026 Anup Kumar, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Everything else is licensed under the [Apache License 2.0](LICENSE) and has its own [software DOI](https://doi.org/10.5281/zenodo.25765362).
