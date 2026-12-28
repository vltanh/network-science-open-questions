# Principal coefficients of the selective trace

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/SelectiveCoefficients/Challenge.lean) · [Comparator](lean/palomar/SelectiveCoefficients/comparator.json)

[Friedman’s question](../../../questions/friedman2008.3.json) asks for the coefficients of the expected selective trace in the permutation model. Write $P_i(k)$ for the polynomial multiplying $(d-1)^k$ at order $n^{-i}$, and let $\tau$ be the minimum order of a supercritical tangle.

The manuscript proposes $P_i=0$ for $1\le i\le\tau$ and a strictly decreasing affine polynomial at the following order. The slope is an explicit sum of rational walk weights. In degree ten, $P_2(k)=7/12-20k/27$. The result uses a fixed window sufficiently large for the order of the expansion. The coefficient formula for finite lengths works at any window size.

Lean proves the Taylor error bound, the averaged cancellation criterion, and supporting estimates and identities for the first loss. The [report](docs/REPORT.md) describes the graph and analytic arguments needed to apply them. See the [credits](CREDITS.md) for sources and review.

## Reproduction

Use Python 3.11 or later with the standard library, the [Lean toolchain](lean/lean-toolchain) and its [pinned dependencies](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/coefficients.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For an independent build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From this package, run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports with Lean, Nanoda and verified Con-Ron.
