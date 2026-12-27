# From quadratic placement to assignment certificates

[Draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/HallPlacement/Challenge.lean) · [Comparator](lean/palomar/HallPlacement/comparator.json)

[Hall](../../../questions/hall1970.1.json) asks how a placement by Laplacian eigenvectors relates to assigning vertices to prescribed sites. [Hadley, Rendl and Wolkowicz](../../../answers/literature--hall1970.1--projection.json) give the relevant projected assignment bound. An orthogonal map fixing the constants preserves the Gram matrix of the centred coordinate columns. For orthonormal columns this recovers Hall’s nonconstant orthogonal modes.

## A bound for permutations

The excess over the relaxed minimum is a weighted sum of [discrepancies between spectral subspaces](docs/paper.pdf#page=2). A single assignment of vertices to sites must work for every subspace. [Theorem 2](docs/paper.pdf#page=3) uses row assignments to bound a chosen part of this sum. The best choice is a linear program in the supplied spectral data. It includes both the projected minimum and the Gilmore–Lawler bound for the Laplacian and the site Gram matrix.

In the [balanced family](docs/paper.pdf#page=5), retaining a single projector pair recovers the full excess while the ordinary row bound recovers a fraction $2/(n-2)$. In the [fractional example](docs/paper.pdf#page=6), the best binary choice gives $1/3$ and fractional weights give $13/36$ in units of the Laplacian gap. A [site price](docs/paper.pdf#page=7) certifies the exact $8/15$.

## Reproduction

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a fixed choice of weights and prices, [assignment.py](checks/assignment.py) takes a dimension and the entry function of Theorem 2. Its certificate contains both levels of matchings and dual potentials. The verifier checks every compatible inequality and equality on the matching. Use integers or fractions for exact comparisons.

The [archive](submission.zip) contains the Lean project. The [replay script](checks/replay.py) runs the axiom audit and checks fresh exports with Lean, Nanoda and verified Con-Ron. See the [report](docs/REPORT.md) for the formal scope and [credits](CREDITS.md) for sources and roles.
