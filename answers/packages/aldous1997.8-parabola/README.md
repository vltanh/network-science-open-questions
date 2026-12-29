# The maximum of reflected Brownian motion with parabolic drift

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/ExcursionMax/comparator.json) · [Credits](CREDITS.md)

[Aldous's question](../../../questions/aldous1997.8.json) asks for the distribution of the all-time maximum. The proposed expression marks excursions higher than the threshold. Each term is a convolution integral, and the next term bounds the error. The kernel uses Brownian excursion area moments and a Dirichlet eigenvalue problem.

Lean checks the discrete inversion theorem and deterministic inequalities. The identification of the moments, the probability arguments and the evaluation of the kernel are in the paper. The numerical example tests the spectral formula and the stability of midpoint convolution at height one. Its floating point output is approximate.

## Verification

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/excursions.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

To replay from [submission.zip](submission.zip), extract the archive into an empty directory, run `lake build` there and use `python3 -B checks/replay.py /path/to/extracted/project` here. The checks use Lean, Nanoda and verified Con-Ron.
