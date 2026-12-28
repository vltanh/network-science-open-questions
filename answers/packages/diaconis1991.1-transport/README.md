# From common stopping laws to path bounds for reversible chains

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/StopRoutes/Challenge.lean) · [Credits](CREDITS.md)

[Diaconis and Stroock](../../../questions/diaconis1991.1.json) ask how geometric bounds on the second eigenvalue relate to stationary times, coupling and duality.

For a finite irreducible reversible chain, let $b(x,y)$ be the least time budget in which walks from $x$ and $y$ can each stop in expectation with a common terminal law. This cost equals half the $\ell^1$ distance of their Green rows. On an edge it gives the relative load of a gradient routing.

Let $\tau=(1-\lambda_2)^{-1}$ for the algebraic second eigenvalue, $A$ the stationary average of the optimal mean times to stationarity, and $Q(x,y)=\pi(x)P(x,y)$. [Kahale's fractional path constant](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/abstracts/1995/95-41.html) $M$ satisfies the proposed sharp comparison

$$\tau\le M\le \tau+\mathbb E_Q b^2\le \tau+\Pr_Q[x\ne y]A^2.$$

Mean coupling times bound the pair costs. For nonnegative spectrum any path bound $B\ge\tau$ gives dual absorption and simultaneous coupling times of mean at most $(n-1)B$. The matrix walk and a biased path witness sharpness. The largest losses of the best deterministic resistance and length bounds relative to $A$ have orders $n^2$ and $n^3$.

The [Lean library](lean/StopRoutes) proves the finite occupation, gradient, metric and arc cost inequalities. Probability constructions, path realizations, spectral arguments and sharp examples are proved in the manuscript.

## Reproduction

Use Python 3.11 or later and the pinned Lean project. The [checks](checks/transport.py) use exact arithmetic and the Python standard library.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/transport.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

To replay from a fresh [archive](submission.zip) extraction, run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" StopRoutes.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/StopRoutes/comparator.json) is at `palomar/StopRoutes/comparator.json` from the archive root. Replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
