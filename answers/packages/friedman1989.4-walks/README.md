# Principal polynomials of irreducible walk types

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof scope](docs/REPORT.md) · [Challenge](lean/palomar/WalkTypes/Challenge.lean) · [Comparator](lean/palomar/WalkTypes/comparator.json)

For $d\ge2$ independent uniform permutations and $q=2d-1$, the draft evaluates the [principal polynomial question](../../../questions/friedman1989.4.json). The type sum converges absolutely at each fixed order. Factoring out the number $2dq^{k-1}$ of reduced words gives

$$
f_0=1,\qquad f_i=0\quad (i>0).
$$

Factoring out $q^k$ gives $F_0=2d/q$ and the same positive-order zeros. The relevant type walks come from irreducible words and cannot reverse an edge immediately.

A trajectory that uses every edge of its connected component can contribute to the ordinary trace at the top exponential rate. Removing those trajectories before extracting the principal polynomial isolates the contribution of the large component. The estimate leaves open the smaller terms at the square-root scale.

The numbered mathematical statements have Lean proofs. Their hypotheses and the manuscript arguments for the graph application are described in the [scope report](docs/REPORT.md). See the [credits](CREDITS.md) for review and tools.

## Reproduction

Use the [pinned toolchain](lean/lean-toolchain), [dependencies](lean/lake-manifest.json) and Python 3.11 or later with the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/walks.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean check extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From the package run `python3 -B checks/replay.py /path/to/extracted/project` to check the library and compare fresh exports using Lean, Nanoda and verified Con-Ron.
