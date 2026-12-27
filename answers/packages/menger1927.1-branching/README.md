# Boundary components and stars of arcs

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/BranchOrder/Challenge.lean) · [Comparator](lean/palomar/BranchOrder/comparator.json)

[Menger’s question](../../../questions/menger1927.1.json) asks whether branching order $m$ forces $m$ arcs that start at a point and are otherwise disjoint. Branching order counts the connected components of the boundaries of arbitrarily small neighborhoods. Ordinary order counts boundary points.

[Theorem 15](docs/paper.pdf#page=7) gives a negative answer for sets in general. For every $m\ge1$ and $k\ge0$, a connected locally connected separable metric space has branching order $m$ at a point, order one elsewhere, and a fan of $j$ arcs there exactly when $j\le k$. The upper bounds use open connected neighborhoods. Lower bounds allow all neighborhoods. [Corollary 14](docs/paper.pdf#page=6) gives examples containing no arc anywhere.

The construction uses a planar Bernstein set $B$. A compact connected set in $B$ is a singleton. A product of the form $B\times(B\times Z)$ has small connected neighborhoods with connected boundaries for a pointed connected locally connected metric space $Z$. A finite bouquet of such products prescribes the branching order. All compact connected sets through the common point lie in a designated copy of $Z$.

In locally compact separable metric spaces the answer is positive. [Theorems 4 to 7](docs/paper.pdf#page=2) give local connectedness of each component and a comparison with ordinary order there. The [classical arc theorem](https://www.mscsnet.mu.edu/~paul/Paper/08bankston.pdf#page=4) then supplies the required fan. This last application is a manuscript argument. Lean proves the numbered results by the arguments of the manuscript. The [scope notes](docs/alignment.md) describe the use of Mathlib.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts require Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite tests](checks/verify.py) check clopen parts of cell complexes, overlapping covers, product boundaries, punctured bouquets and fans of paths. The [proof replay](checks/replay.py) audits the declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

The [archive](submission.zip) contains the standalone Lean project. For a clean build, extract it into an empty directory and run `lake build` there. From the answer package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
