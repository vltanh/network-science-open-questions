# Spectral separation for induced walk graphs

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/HigherBlocks/Challenge.lean) · [Comparator](lean/palomar/HigherBlocks/comparator.json)

[Friedman’s question](../../../questions/friedman2008.13.json) concerns the spectrum after deleting an arbitrary set of walk blocks. For a finite Markov kernel $T$ with strictly positive stationary law, let $\beta_m$ be the norm of $T^m$ on mean-zero stationary $L^2$. The proposed bound is

$$
|\lambda|^m\le(1+\beta_m)/2
$$

for every eigenvalue of a nonnegative matrix dominated entrywise by $T$, except possibly one copy of its spectral radius. For a fixed connected nonbipartite regular graph and at least two choices of continuation per dart the worst separation from the full growth rate is of order $1/S$ at block length $S$.

For rare deletions, a first-visit estimate controls the leading eigenvalue. In a regular expander with a localized tangle this gives an explicit exponential limit for the linear selective trace. The [report](docs/REPORT.md) separates the formal estimates from their graph and operator applications. See the [credits](CREDITS.md) for sources and review.

## Reproduction

Use Python 3.11 or later with the standard library, the [Lean toolchain](lean/lean-toolchain) and its [pinned dependencies](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/blocks.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For an independent build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From this package, run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports with Lean, Nanoda and verified Con-Ron.
