# Cluster volume in a stationary renewal environment

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Renewal/comparator.json) · [Credits](CREDITS.md)

The [question](../../../questions/aizenman1987-sharpness.1.json) asks whether stochastic translation invariance suffices for sharpness. [Beringer, Pete and Timár](https://arxiv.org/abs/1609.07043v3) give a negative answer for the averaged law using dependent deletions in the square lattice.

This draft considers strictly positive couplings $J_e$ equal to $1$ or $\varepsilon$ with $0<\varepsilon<1$. Bonds open independently at probabilities $1-e^{-\beta J_e}$ given the environment. Throughout $\log 2<\beta<(\log 2)/\varepsilon$ the volume tail averaged over the environment has power $1-\alpha$, where $1<\alpha<2$ is the renewal exponent. The quenched volume tail has stretched exponential exponent $\alpha/(\alpha+1)$. Both exponent statements allow $o(1)$ errors in the powers.

Thick subcritical strips impede travel in a fixed environment. Reaching a long good strip and opening a path along its side gives the matching volume exponent. The mean cluster size diverges under the averaged law, while all moments are finite for almost every fixed environment.

[Lean](docs/alignment.md) verifies the abstract estimates. The construction, its percolation probabilities and the evaluation of the thresholds are manuscript proofs.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/renewal.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract the [archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [finite checks](checks/renewal.py) test the equilibrium renewal law, fractional-moment argument at power one, width bound, cell coloring and volume estimates. They enumerate bond states on a rectangle, including weak columns and conditioning on open bonds along one side.
