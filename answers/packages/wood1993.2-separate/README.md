# Positive terms in violated path inequalities for network interdiction

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/MarkedPath/comparator.json) · [Credits](CREDITS.md)

[Wood’s question](../../../questions/wood1993.2.json) asks how hard it is to separate type I path inequalities when some surviving-arc variables are positive. [Altner, Ergun and Uhan](https://doi.org/10.1016/j.orl.2009.09.013) solve ordinary separation by minimum cost flow. When no zero-cost violation exists, every violation they find uses a positive term.

The draft studies the additional requirement that the returned inequality itself contain a positive term even when zero-cost violations exist. The decision problem is NP-complete even at an optimal fractional vertex with unit capacities and budget two. The construction encodes a simple directed path through a prescribed vertex. Every eligible family in the construction has maximum size.

The [correspondence](docs/alignment.md) describes the checked reduction and the complexity arguments in the manuscript. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/paths.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The finite checks enumerate directed cores on four vertices with the required unique departure, and include larger cores with a shared bottleneck or a simple through path. They test the LP, the rank of its active constraints, arc-disjoint families from every start and the split graph for trails.

For a clean replay, extract [the archive](submission.zip) in an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
