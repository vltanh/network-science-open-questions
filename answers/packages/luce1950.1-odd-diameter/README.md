# Minimum size of digraphs with odd diameter

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/OddDiameter/Challenge.lean) · [Comparator](lean/palomar/OddDiameter/comparator.json)

[Luce](../../../questions/luce1950.1.json) requires a directed walk of positive length between every ordered pair, including returns. In [Gol’dberg’s example](../../literature--luce1950.1.json), cycles of lengths $4,3,3$ share one vertex. The graph has $m=8$ vertices and $p=10$ arcs, and every required walk can be chosen with length at most $n=5$. Thus $2m>n+p$.

## Sharp replacement

For $n=2k+1\ge5$ and $m>n$, the [draft](docs/paper.pdf#page=1) gives the minimum number of arcs

$$
m+\left\lfloor\frac{m-3}{k}\right\rfloor -
\mathbf 1_{\{m=2n+1,\ n\equiv 1\bmod 6\}}.
$$

This applies to both an upper budget and exact positive diameter. For ordinary diameter the range is $m>n+1$. The flower of [Hirschberg and Wong](https://doi.org/10.1016/0095-8956(79)90042-X) attains the first term. At the exceptional orders the unique minimizer up to isomorphism is the [subdivided bidirected triangle](../../literature--luce1950.1--circular.json).

The [comparison of run endpoints](docs/paper.pdf#page=9) rules out smaller graphs. The [consequences for Znám’s conjecture](docs/paper.pdf#page=11) include a gap growing linearly with order for each fixed odd diameter at least five. The [stability theorem](docs/paper.pdf#page=12) shows that near minimum size, disjoint runs of $k$ forced steps cover all but a vanishing fraction of the vertices in one orientation.

## Examples

The [calculator](checks/extremal.py) prints the minimum and the outgoing neighbors of each vertex. The inputs are the order and the diameter budget.

```sh
python3 -B checks/extremal.py 15 7
python3 -B checks/extremal.py 11 5
python3 -B checks/extremal.py 6 5 --ordinary
```

At positive budget seven the first example uses the triangle and needs $18$ arcs. The second uses a flower with $15$ arcs. The last uses a directed cycle, whose shortest positive returns are too long for the positive budget.

## Verification

Use Python 3.11 or later and the pinned [Lean toolchain](lean/lean-toolchain). Run from the package root.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
```

The [Lean project](lean) proves the sharp minimum in both ranges. It constructs loopless minimizers at exact diameter and gives an adjacency-preserving bijection for the exceptional case. The lower bound allows loops. The [report](docs/REPORT.md) maps the manuscript to the formal proof, including the quantitative packing estimate and the degree correction at diameter five.

The [archive](submission.zip) contains the project at its root. Extract it into an empty directory. [Solution](lean/palomar/OddDiameter/Solution.lean) imports the proof library independently of the statement placeholders. [Replay](checks/replay.py) assumes a trusted build, audits axiom use and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. See [credits](CREDITS.md) for roles.
