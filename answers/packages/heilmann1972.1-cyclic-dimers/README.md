# Dimer entropy at saturation on periodic graphs

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/DimerLimit/Challenge.lean) · [Comparator](lean/palomar/DimerLimit/comparator.json)

[Heilmann and Lieb](../../../questions/heilmann1972.1.json) ask for the free energy at the greatest dimer density. On a torus let $Z_j$ be the total weight of matchings of size $j$, let $N$ be the order, and write $\nu$ for the maximum size. The draft gives an affirmative answer for the finite-range periodic model, with arbitrary positive weights on the support. Periods may be skew. The shortest nonzero period $L$ must tend to infinity.

For every feasible sequence with $j/N\to r$,

$$
\frac{\log Z_j}{N}\longrightarrow \inf_\mu(P(\mu)-r\mu),
\qquad
P(\mu)=\lim\frac{1}{N}\log\sum_i Z_i e^{i\mu}.
$$

In particular this holds for $j=\nu$, including periods on which $\nu/N$ falls short of the limiting maximum $\rho$. The error at maximum size is $O((\log L)/L)$, sharp on odd cycles. When $\nu/N=\rho$, the upper error is $O(1/L)$.

## What controls the endpoint

The [finite estimate](docs/paper.pdf#page=7) bounds the excess of the tilted pressure over its final affine asymptote by $C e^{-c\mu}$ per site. It suffices to bound the degree, the log weights and the number of weight-preserving edge orbits. The [limit theorem](docs/paper.pdf#page=9) only needs pointwise convergence of the finite pressures in this class. It includes finite quotients of groups with a fixed displacement pattern that become injective on each fixed finite set.

The [period test](docs/paper.pdf#page=12) gives an exact formula for the loss of density. A power of two determines which sufficiently large scalar periods attain $\rho$. A polynomial algorithm computes a periodic maximum-density matching from the graph of cell types, including a periodic perfect matching whenever any infinite perfect matching exists. The [switch example](docs/paper.pdf#page=14) explains why fixed local statistics alone give insufficient control.

The [inverse problem](docs/paper.pdf#page=15) asks how large the Gibbs activities must be to realize prescribed matching marginals. Within $(1-\delta)$ times the matching polytope the largest possible activity grows as $\exp(\Theta(1/\delta))$. Under vertex transitivity preserving the activities the order is $\exp(\Theta(\log^2(1/\delta)))$. The draft gives a finite-order refinement and bounds for entropy at nearby marginals.

## Computation

[periods.py](checks/periods.py) takes an order, a dimension and edges `(i, j, u)` from type `i` in any cell `x` to type `j` in cell `x + u`. The following example has edges of length four on the integer line. Run it from `checks/` with NetworkX 3.7.

```python
from fractions import Fraction
from periods import Pattern

g = Pattern(1, 1, [(0, 0, (4,))])
rule = g.optimum()
assert rule.density == Fraction(1, 2)
assert rule.period() == 8
assert g.torus([(20,)]) == 8
assert g.torus([(24,)]) == 12
assert g.threshold() == (Fraction(1, 2), 8)
```

`rule.outgoing(x)` gives the selected oriented edges starting in cell `x`, each undirected pair represented once. The method `optimum()` works on the cell, with no expansion of the period. Its optional argument specifies a scalar power-of-two period or a tuple of cyclic orders that are powers of two. The exact quotient and eventual divisibility methods `torus` and `threshold` enumerate subsets of the type graph. The rows passed to `torus` generate the full-rank period lattice. Loops after quotienting are discarded.

## Verification

Use Python with NetworkX 3.7 for the finite tests and the [pinned toolchain](lean/lean-toolchain) for the Lean scripts. From the package root run

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
python3 -B checks/ladder.py
python3 -B checks/activities.py
(cd lean && lake build)
python3 -B checks/replay.py
```

The [archive](submission.zip) contains the Lean project. The replay script checks the axiom audit and compares fresh local exports of Challenge and Solution with the default kernel, Nanoda and verified Con-Ron. The [report](docs/REPORT.md) distinguishes the kernel statements from the manuscript results. The mathematical claims are drafts pending independent review.
