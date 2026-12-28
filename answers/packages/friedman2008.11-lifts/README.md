# Spectral edges of permutation covers

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/LiftEdges/Challenge.lean) · [Comparator](lean/palomar/LiftEdges/comparator.json)

[Friedman’s question](../../../questions/friedman2008.11.json) asks whether the largest new adjacency eigenvalue of a random lift is at most the spectral radius of the universal cover with probability tending to one.

For a bouquet of whole loops the negative answer follows from [contiguity](https://doi.org/10.1017/S0963548301005065) and the [edge theorem for uniform simple regular graphs](https://arxiv.org/abs/2412.20263v2). The draft proposes a stronger comparison. The limiting probability in the permutation model is the orthogonal Tracy–Widom distribution function at zero, about 0.83. The argument gives the same limit for simple bases built from equally subdivided petals with matching tree decorations. Two triangles with one common vertex give an example.

The formal results concern finite matrix and scalar estimates. The limiting law, including its reliance on a preprint, is discussed in the [report](docs/REPORT.md) and [manuscript](docs/paper.pdf). See the [credits](CREDITS.md) for sources and review.

## Reproduction

Use Python 3.11 or later with the standard library, the [Lean toolchain](lean/lean-toolchain) and its [pinned dependencies](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/lifts.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports with Lean, Nanoda and verified Con-Ron.
