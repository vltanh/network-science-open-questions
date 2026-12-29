# Predicting the steps and positions of a nearest-neighbour walk

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Forecast/comparator.json) · [Credits](CREDITS.md)

[Benjamini, Pemantle and Peres](../../../questions/benjamini1998.4.json) ask how quickly position predictability can decay when the increments are hard to predict. The increment constraint here bounds the absolute conditional mean of a future sign by $B(k)$. Equivalently the probability of guessing that sign is at most $(1+B(k))/2$ for every history.

For nonincreasing $B(k)\in[0,1]$ and $p(k)\in(0,1]$, put

$$
Q_m=2^{-m/2}\left(1+\sum_{i=0}^m2^{i/2} B(2^i)\right).
$$

The proposed criterion for attaining position predictability $O(p(k))$ subject to the increment constraint is

$$
\sup_{m\ge0}\frac{1}{Q_m}\sum_{j\ge m}\frac{1}{2^j p(2^j)}<\infty.
$$

The supremum gives the optimal multiplicative constant within universal factors. Necessity uses a stochastic upper distribution and the expected maximum of two samples. Sufficiency uses stationary ergodic increments driven by overlapping Gaussian windows.

At $B(k)=1/\sqrt{k}$ one walk attains position predictability of order $1/(\sqrt k(1+\log k))$ at every horizon. For $B(k)=(1+\log k)^{-2}$ the pointwise order $(1+\log k)^2/k$ requires a walk chosen for the individual horizon. A simultaneous bound needs an extra logarithm.

Lean verifies the deterministic recurrences, the finite pair estimate, the allocation theorem and the Gaussian slope inequality. The probabilistic connections, the construction and the optimality statements are manuscript arguments. Expert review remains open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/profiles.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The check uses rational arithmetic for conditional laws with periodic transition probabilities, including deterministic and independent increments. It compares the upper law with the averaged convolution and computes the exact drop of the maximum potential. High-precision allocation tests cover a zero budget and a concentrated request. Numerical tests check the derivative along a normal coordinate using finite differences at and between dyadic horizons.

For a clean replay, extract [the archive](submission.zip) in an empty directory and run `lake build` there. Then run `python3 -B checks/replay.py /path/to/extracted/project` from this package to audit axioms and run comparison with Lean, Nanoda and verified Con-Ron.
