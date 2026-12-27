# Perfect matchings in spectral expanders

For a graph on an even number $N$ of vertices, let $R$ be the number of matchings leaving a pair of vertices uncovered divided by the number of perfect matchings. Jerrum and Sinclair ask for simple deterministic conditions that keep $R$ polynomial. The [manuscript](docs/paper.pdf) studies a spectral condition, the error in treating edges as equally likely and the effects of prescribing the unmatched vertices.

## A finite criterion

Let $P$ be the normalized adjacency matrix of a simple $d$-regular graph with $d>0$, and bound the absolute values of its eigenvalues on centered vectors by $\rho$. Write $t=1/N$, $\beta=1/d$, $r_0=1$, $r_1=\beta$, and $r_j=t+\beta\rho^{j-2}$ for $j\ge2$. The collision sum is

$$B_\ell=2\sum_{\substack{i+g+j=\ell\\i,j\ge0,\ g\ge1,\ i+j>0}}r_g\min(r_i,r_j).$$

Choose an integer $n\ge3$. For both $\ell=n-1$ and $\ell=n$, require $0<L\le t-\beta\rho^{\ell-2}-B_\ell$ and $t+\beta\rho^{\ell-2}\le U$. Then a perfect matching exists and

$$\frac{\binom N2}{d}\frac{L}{U+L\beta}\le R\le\frac{\binom N2}{d}\frac UL.$$

[Theorem 12](docs/paper.pdf#page=27) includes weighted matrices. The [Lean proof](lean/SpectralMatching/Finite.lean) starts from the row sums, nonnegativity, symmetry, entry cap and contraction inequality. The [correspondence](docs/REPORT.md) gives the definitions, scope and comparison with the manuscript.

For a numerical test, pass the graph order, degree, absolute contraction bound and forward walk length to [interval](checks/spectral_budget.py). It returns rational bounds or `None` when the lower bound on walk weights is nonpositive.

```python
from fractions import Fraction
from checks.spectral_budget import interval

n, d = 10**12, 10**4
low, high = interval(n, d, Fraction(1, 2), 81)
```

## Arbitrarily slow degree growth

For any fixed $\rho<1$ and $d$ sufficiently large in terms of $\rho$, the draft gives $R=(1+O_\rho(1/d))N^2/(2d)$. For balanced bipartite graphs, use $N$ for the size of a side and bound the singular norm of the normalized biadjacency matrix on centered vectors by $\rho$. The corresponding estimate is $(1+O_\rho(1/d))N^2/d$.

The [averaged bound](docs/paper.pdf#page=10) applies to every coupling of uniform vertices supported on distinct pairs, or on opposite sides in the bipartite setting. Individual pairs can have persistent error when degree grows like $\log N$. The [examples](docs/paper.pdf#page=12) produce this effect in simple regular graphs, even for the inclusion probability of a specified edge. These asymptotic estimates, the determinant corrections and the Poisson approximation are manuscript results outside the Lean proof.

## Verification

From the package directory run the following commands with Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/spectral_budget.py
python3 checks/spectral_checks.py
python3 checks/spectral_determinants.py
python3 checks/spectral_monomers.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root. The [Challenge](lean/palomar/SpectralMatching/Challenge.lean) gives definitions and statements with proof placeholders. The [Solution](lean/palomar/SpectralMatching/Solution.lean) imports the library. [Replay](checks/replay.py) requires a trusted local build. It audits axiom dependencies and compares fresh exports under Lean, Nanoda and verified Con-Ron. See [credits](CREDITS.md) for research roles.
