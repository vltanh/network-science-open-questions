# A universal curve of order three

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/PortCurve/Challenge.lean) · [Comparator](lean/palomar/PortCurve/comparator.json)

[Menger’s question](../../../questions/menger1927.4.json) asks whether a curve of order $n$ can contain a homeomorphic image of every curve of order $n$, at least for some $n$. The [main theorem](docs/paper.pdf#page=1) gives such a curve for $n=3$, including sources of lower order. A triod forces the lower bound, so the least possible order is $f(3)=3$.

The key step is to [move the frontier points](docs/paper.pdf#page=3) of small neighborhoods to points of order at most two. Then finite cuts can be represented by edges of a multigraph. A [quotient of nested vertices](docs/paper.pdf#page=6) gives the host. Its [finite graphs](docs/paper.pdf#page=8) allow each source piece to wait for the requested pattern by trimming small collars at its boundary points.

For each $b\ge3$ the construction gives a host of order $b$ whose nondegenerate subcontinua are exactly the continua with property $P_b$ up to homeomorphism. This property requires a common set of permitted frontier points with the stronger bound two at its members. For $b\ge4$ the Sierpiński triangle shows the restriction matters. The general case for those orders remains open here.

Lean proves the numbered results, including the order reduction, collar lemma, cut trimming and criteria for the quotient and for embeddings. The finite refinement argument and construction of a diagram with suitable drawings are in the manuscript. The [scope notes](docs/alignment.md) identify the hypotheses of the formal theorems.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts require Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/verify.py) test cut inequalities, overlap removal, local pattern attachments with unused labels and persistent edges starting with parallel edges. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
