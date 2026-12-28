# A direct solution of the primed recurrence for multigraphs of fixed excess

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/PrimedExcess/Challenge.lean) · [Comparator](lean/palomar/PrimedExcess/comparator.json)

The [question](../../../questions/janson1993.10.json) asks for the polynomial structure of the primed coefficients directly from their recurrence. Put $j=2r-d$, $D=z\,d/dz$ and $J=V+DV/3$. The power series $V$ starts at one and satisfies

$$
 (3-12z^2-4zV)J^2+12zJ-3=0.
$$

The answer is

$$
 e'_{rd}=\frac{(6r-2d)!}{2^{5r}3^{2r-d}(3r-d)!(2r-d)!}[z^d]V^jJ .
$$

The extracted coefficient is polynomial in $r$ of degree $d$, with leading coefficient $(-2)^d/d!$ and root $d/3-1/2$ when $d>0$.

Lean proves the direct solution starting from equation (7.26) of Janson, Knuth, Łuczak and Pittel. The identification of the normalized entries with multigraph counts uses the original source.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/verify.py) compare the column and Newton formulas with the coupled recurrences (7.24) and (7.25), including both ends of each row. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
