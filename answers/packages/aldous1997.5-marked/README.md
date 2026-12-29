# Marked excursions with parabolic drift by insertion at inverse local time

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/MarkedLaw/comparator.json) · [Credits](CREDITS.md)

[Aldous's marked excursion question](../../../questions/aldous1997.5.json) asks for direct proofs by stochastic calculus. The manuscript derives the joint count law for all mark multiplicities at least two and evaluates equation (80) at zero drift parameter. Insertion gives the conditional exponential levels and occupation identity of the [size-bias question](../../../questions/aldous1997.4.json).

Lean checks the likelihood factorization, deterministic bounds, coefficient identities and finite normalization sum. The stochastic and analytic arguments are in the manuscript. The diagnostic script compares exact rational coefficients and evaluates contour integrals by numerical quadrature. The numerical output has no interval guarantee.

## Verification

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/marked.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

To replay from [submission.zip](submission.zip), extract the archive into an empty directory, run `lake build` there and use `python3 -B checks/replay.py /path/to/extracted/project` here. The checks use Lean, Nanoda and verified Con-Ron.
