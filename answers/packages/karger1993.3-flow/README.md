# Exact parallel flows across global minimum cuts

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/GlobalFlow/comparator.json) · [Credits](CREDITS.md)

[Karger](../../../questions/karger1993.3.json) asks for a maximum flow witnessing a global minimum cut. The draft gives an RNC algorithm for nonnegative binary capacities. The terminals can be any pair on opposite shores. Rounded flow leaves a small deficit. Contracting the strongly connected components of arcs with large residual capacities gives an order of width at most two. A minimum constrained slack determines a bounded return transfer and permits independent recursion.

The finite quotient arguments are in Lean. The graph construction, lift and complexity proofs are in the manuscript. The deterministic variant uses an external preprint. Expert review remains open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/flows.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Finite tests](checks/flows.py) enumerate capacities from a fixed alphabet through order four. They check all terminal pairs separated by a global minimum cut, integral correction, the slack bounds during recursion and capacity after lifting. Paths, cycles and random perturbations exercise long chains, incomparable components and parallel edges. The reference implementation uses exhaustive cuts and sequential augmentations for the initial flow.

Extract [the archive](submission.zip) into an empty directory for a fresh replay. Run `lake build` there and `python3 -B checks/replay.py /path/to/extracted/project` from this package to audit the axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
