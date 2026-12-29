# An intermediate Ising phase on transitive hyperbolic graphs

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/HyperbolicIsing/comparator.json) · [Credits](CREDITS.md)

The [question](../../../questions/evans2000.8.json) asks when the zero-field Ising model has multiple Gibbs states with an extremal free state over an interval of temperatures.

For unit ferromagnetic interactions on any connected locally finite nonamenable vertex-transitive Gromov-hyperbolic graph, the draft proves this for $\beta_c<\beta\le\beta_c+\epsilon$ for some $\epsilon>0$. This includes regular cocompact hyperbolic plane tilings. The proof allows nonunimodular automorphism groups.

At criticality it bounds the sum of the free correlations over each sphere. A weighted path metric supplies a common separator for vertices in a given direction. Their share of the sphere sum decays sufficiently quickly to bound the two-point operator on $\ell^2$. The four-point inequality extends this bound to the interval, and a conditional variance estimate gives extremality among all Gibbs states.

The classification for arbitrary transitive graphs remains open here. A sufficient next step is to obtain a critical operator bound without hyperbolicity. The [Lean results](docs/alignment.md) are the abstract estimates in the argument. The statistical mechanics and geometric steps are manuscript proofs.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/ising.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract the [archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The rational checks enumerate finite spin laws with and without pins. They test single-site influences, separator inequalities, four-spin moments and conditional variances. Regular trees supply explicit shell and direction sums and the boundary for row square summability.
