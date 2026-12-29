# Poisson approximation for long excursions in the critical random graph

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/ExcursionPoisson/comparator.json) · [Credits](CREDITS.md)

[Aldous's question](../../../questions/aldous1997.7.json) asks for explicit bounds on a Poisson approximation for reflected Brownian excursion lengths. For parameter $t=-r$ and cutoff $a$, the manuscript gives a Stein–Chen bound for the point process on $[a,\infty)$ and a first-order error formula. The proposed criterion for convergence in total variation is $r^2a\to\infty$ as $r\to\infty$.

Lean checks the finite deletion identity, the real derivative and deterministic estimates. The probabilistic and asymptotic proofs are in the manuscript. The example script checks the deletion identity in rational arithmetic, the Poisson centered square and the explicit upper bound at a cutoff with unit expected Poisson count.

## Verification

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/poisson.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

To replay from [submission.zip](submission.zip), extract the archive into an empty directory, run `lake build` there and use `python3 -B checks/replay.py /path/to/extracted/project` here. The checks use Lean, Nanoda and verified Con-Ron.
