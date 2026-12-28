# Bisection bounds from spectra and all-pairs routing

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/BisectionBounds/Challenge.lean) · [Comparator](lean/palomar/BisectionBounds/comparator.json)

On connected simple graphs of even order $n$, write $R=n^2/(4C)$ for Leighton's certificate using minimum all-pairs edge congestion $C$. Let $B$ range from the optimized eigenvalue bound of Donath and Hoffman to the optimized row program in [Barnes and Hoffman](https://doi.org/10.1016/B978-0-12-566780-7.50007-6). Each uses a diagonal with prescribed trace.

| Largest ratio | Before rounding | Each bound rounded up | Examples |
| --- | --- | --- | --- |
| $R$ over $B$ | $\Theta(n)$ | $\Theta(n^{2/3})$ | Paths for the real values, clique chains for the ceilings |
| $B$ over $R$ | $\Theta(n^2)$ | $\Theta(n^2)$ | Unequal cliques joined by a bridge |

A [balanced circle](docs/paper.pdf#page=3) bounds the row program simultaneously for all permitted diagonals and eigenbases. The [ceiling estimate](docs/paper.pdf#page=6) uses the edge counts of cuts between ordered coordinates. [Preis](https://digital.ub.uni-paderborn.de/hsmig/download/pdf/2296#page=53) compared congestion with the unshifted second eigenvalue estimate. The draft addresses the [catalogue question](../../../questions/barnes1984.1.json) for equal halves, with a one-sided comparison for other part sizes.

The Lean proofs cover the numbered results in their energy and variational forms. The asymptotic deductions, exact path loads, upper comparison with the semidefinite bound, fixed-diagonal refinement and rounding estimates are manuscript arguments. See the [scope report](docs/REPORT.md) and [credits](CREDITS.md).

## Reproduction

Use the [pinned toolchain](lean/lean-toolchain), [dependencies](lean/lake-manifest.json) and Python 3.11 or later with its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/bisection.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [submission.zip](submission.zip) into an empty directory, run `lake build` there and pass the extracted root to `python3 -B checks/replay.py /path/to/extracted/project` from this package. The script audits the library and compares fresh exports with Lean, Nanoda and verified Con-Ron.
