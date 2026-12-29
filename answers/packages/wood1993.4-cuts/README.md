# Cut indicators and budget constraints in network interdiction

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/CutCredit/comparator.json) · [Credits](CREDITS.md)

[Wood’s question](../../../questions/wood1993.4.json) concerns the LP relaxation of the displayed Model 1C on page 15 of [Deterministic network interdiction](https://doi.org/10.1016/0895-7177%2893%2990236-R). Its replacement budget permits a negative difference of cut indicators. On a directed diamond this pays for breaking both paths despite a budget that can break only one. With all cuts selected the printed LP can still have value zero while the basic LP bound is positive.

The draft derives the exact projection and a sharp bound on the excess resources. Requiring the sink indicator to be at least the source indicator for every selected cut preserves the integer optimum and restores dominance. With integral costs and budget $R$ the repaired bound is at most $R+1$ times the basic bound. This is attained before preprocessing unaffordable arcs. A simple acyclic network gives a factor $R$ with all arcs individually affordable.

The [correspondence](docs/alignment.md) distinguishes the Lean results from the graph interpretations and knapsack choices. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/cuts.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay, extract [the archive](submission.zip) in an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
