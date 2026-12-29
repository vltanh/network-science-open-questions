# Log-periodic scaling of stationary tree walks

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/SpinLimits/comparator.json) · [Credits](CREDITS.md)

[Question 6](../../../questions/benjamini1998.3.json) concerns a uniformly chosen position on a tree level. In Section 4 of [Benjamini, Pemantle and Peres](https://arxiv.org/abs/math/9701227) the first $\ell$ children copy their parent and the rest redraw. The draft covers this model and independent copying with probability $\ell/b$ followed otherwise by a fair redraw.

At $H=\log_b\ell$ neither model has a full scaling limit. The draft identifies all subsequential laws, proves non-Gaussianity and gives an exact variance correction. For the literal exponent $\ell/b$ in Question 6 of the author manuscript, the first model converges to zero when $(b,\ell)=(3,2)$ and has non-tight endpoints for every other admissible integer pair.

Lean proves deterministic implications of the variance and moment bounds, including failure of convergence given the phase limits and derivative obstruction. The stochastic construction and analytic estimates are manuscript arguments.

## Verification

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/profile.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The Python script compares the stationary covariance recursion with the profile corrected for finite sample size using rational arithmetic. In the fixed-copy model let $Z=U-U'$ for independent base-$b$ digit samples. Conditioning on the first digits gives $\mathbb E|Z|=(\ell^2-1)/(3(b\ell-1))$ and a recursion for $\mathbb E|x-Z|$. Subtracting $\mathbb E|Z|$ gives the positive-part kernel at $x\ge0$ by symmetry. Below $(1-(\ell-1)/(b-1))/b$ only coincident first digits can contribute. This closes the infinite series by geometric summation. Independent copying uses the triangular difference density. Decimal output is illustrative.

To replay from [submission.zip](submission.zip), extract the archive into an empty directory, run `lake build` there and use `python3 -B checks/replay.py /path/to/extracted/project` here. The checks use Lean, Nanoda and verified Con-Ron.
