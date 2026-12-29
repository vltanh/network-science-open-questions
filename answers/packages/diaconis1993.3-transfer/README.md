# The bottom of the exclusion spectrum on the transposition graph

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/SwapEnergy/comparator.json) · [Credits](CREDITS.md)

[Diaconis and Saloff-Coste](../../../questions/diaconis1993.3.json) ask how much one can improve the lower bound on the smallest exclusion eigenvalue at half filling. Write $n=k!$ and $d=k(k-1)/2$. Equations (5) and (15) of [Anshu, Gosset and Morenz](https://doi.org/10.4230/LIPIcs.TQC.2020.7) imply $-1/d$ by restricting their quantum Max Cut operator to the sector with $n/2$ particles.

This draft uses signed weights and a bound on the number of common neighbors. Put $D=(d-1)(d-3)$ and $F=3(d+1)^2+d^2$. For $k\ge3$ the lower bound with $r$ particles is

$$\beta_{\min}\ge 1-\frac{n(d+1-D/F)}{2rd}.$$

A matching trial vector gives the other inequality at half filling,

$$-\frac{1-D/F}{d}\le\beta_{\min}\le-\frac1{2d-1}.$$

The leading constant remains open. Lean covers the binary exchange inequalities, codegree correction, scaled eigen-equation and variational inequality for a directed move certificate. The permutation argument, restriction to particle sectors, matching construction, Rayleigh principle and limits are given in the manuscript.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). Run these commands in the package directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/spectrum.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract [the archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [exact checks](checks/spectrum.py) enumerate products of transpositions, use rational Schur complements in small particle sectors, test complete bipartite equality and enumerate the matchings in small bipartite graphs.
