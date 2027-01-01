# A converse to Aldous's criterion for Brownian component masses

[Hexagon preprint](https://hexagonmath.org/abs/2701.00629v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00629v1) · [AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Entrance/comparator.json) · [Credits](CREDITS.md)

[Aldous's question](../../../questions/aldous1997.2.json) concerns deterministic positive vertex weights $x_i$ and independent edges with probabilities $1-\exp(-q x_i x_j)$. Each component has mass equal to the sum of its vertex weights. Write $\sigma_r=\sum_i x_i^r$.

The ranked component masses converge in distribution in $\ell^2$ to the excursion lengths of reflected Brownian motion with parabolic drift at time $t$ if and only if

$$
\frac{\sigma_3}{\sigma_2^3}\to 1,\qquad
q-\frac{1}{\sigma_2}\to t,\qquad
\frac{\max_i x_i}{\sigma_2}\to 0.
$$

[Aldous, Proposition 4](https://doi.org/10.1214/aop/1024404421) gives sufficiency. For necessity, mark components independently with probabilities $1-e^{-s z}$ given their masses $z$. The total mass of the marked components has a first-passage representation. For a single fixed $s>0$, convergence to the time when $B(u)+tu-u^2/2$ first reaches $-s$ is equivalent to the displayed conditions.

The short-time crossing probability identifies the Brownian variance and the drift. A persistent weight would then prevent a crossing with positive probability. In the other direction, the increments of nested marked masses approximate the individual component masses after sorting.

Lean proves the ranked and marked criteria from the graph model and constructs the limiting excursion vector. The general unequal-grid characteristic function calculation and the rescaled example concerning deletion are in the manuscript. Human expert review remains open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/marks.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The finite check enumerates bond and mark configurations, then computes the law independently using discretized exponential clocks. Integer weights, $q=\log 2$ and integer $s/q$ make every probability rational and every possible end of service integral. Comparing the joint laws at nested levels tests the dependence between readings. The script checks the sorting error, the scale inequalities at high precision and the persistent-weight example over the rationals.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this package for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
