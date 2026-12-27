# Strict local optimality in balanced graph partitioning

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/StrictExchange/Challenge.lean) · [Comparator](lean/palomar/StrictExchange/comparator.json)

Consider a balanced graph partition where every different partition retaining a whole block costs strictly more. A better partition must split every block. The [Kernighan and Lin question](../../../questions/kernighan1970.1.json) asks how to find a simultaneous interchange. This draft determines how hard that search can be even when one edge is all that can be saved.

For a graph on $N$ vertices and $3\le h\le N$, the improving partitions modulo names correspond bijectively to its $h$-cliques. No inequivalent partition ties the starting cost. A representative of each improving partition uniquely minimizes the number of vertex edits. For $k\ge3$ blocks the following constructions both save exactly one undirected edge per improvement.

| Construction | Block size | Departures per block in the nearest labeling | Geometry |
| --- | --- | --- | --- |
| [Theorem 18](docs/paper.pdf#page=5) | $16N$ | $h$ | Connected graph, universal vertex in each relevant block |
| [Theorem 39](docs/paper.pdf#page=10) | $16NQ$ | $hQ$ | Connected cubic bipartite graph, connected blocks, all cut edges form a matching |

Here $Q=200(16kN+2)^2$. Theorem 18 includes $k=2$, where the strictness condition is vacuous. Theorem 27 gives the simulation with a sharp rounding guarantee. Theorem 40 counts solutions of a formula by selecting first true positions.

Section 7 gives the complexity consequences. Improvement is NP-hard even under the cubic promise. Counting improving partitions modulo names is parsimoniously hard for #P, including when the minimum distance is a prescribed rational fraction in $(0,1/16)$ of the vertices. For simple unweighted graphs the edit radius gives a W[1]-complete decision problem. The radius lower bound uses the linear order construction. These classifications and running times are manuscript arguments. Lean proves the numbered results.

## Reproduction

Use the [pinned toolchain](lean/lean-toolchain) and [dependency manifest](lean/lake-manifest.json). The Python checks use the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py --exhaustive
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [constructor](checks/encoding.py) uses unordered edge pairs. Its arguments `n,h,k` stand for $N,h,k$ above. The [tests](checks/verify.py) enumerate balanced assignments with anchors fixed on small inputs, sample anchor displacements and check the cut formula, contact permutations, supported roundings and truth tables. Without `--exhaustive` they use smaller input ranges. The [replay](checks/replay.py) audits the declarations and sends fresh exports to Comparator with Lean, Nanoda and verified Con-Ron.

The [archive](submission.zip) contains the standalone Lean project. To reproduce a clean build, extract it into an empty directory, run `lake build` there and run `python3 -B checks/replay.py /path/to/extracted/project` from this package. See the [formal scope](docs/REPORT.md) for the relationship with local bisection and the [credits](CREDITS.md) for attribution.
