# A converse to Aldous's criterion for Brownian component masses

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Entrance/comparator.json) · [Credits](CREDITS.md)

[Aldous's question](../../../questions/aldous1997.2.json) concerns deterministic positive vertex weights $x_i$ and independent edges with probabilities $1-\exp(-q x_i x_j)$. Each component has mass equal to the sum of its vertex weights. Write $\sigma_r=\sum_i x_i^r$.

The draft proposes that convergence in distribution of the ranked masses in $\ell^2$ to the standard multiplicative coalescent at time $t$ is equivalent to

$$
\frac{\sigma_3}{\sigma_2^3}\to 1,\qquad
q-\frac{1}{\sigma_2}\to t,\qquad
\frac{\max_i x_i}{\sigma_2}\to 0.
$$

[Aldous, Proposition 4](https://doi.org/10.1214/aop/1024404421) proves sufficiency. For necessity, mark components with probability $1-\exp(-s\,\mathrm{mass})$ independently given their masses. Their total marked mass recovers first-passage probabilities of an exploration walk. A second difference bounds its parameters. The short-time minimum identifies its Brownian variance and the long-time minimum bounds the compensation for jumps. Equality of mean minima then excludes any persistent positive weight.

Lean verifies the queue identity, deterministic estimates on the input weights, a comparison of integrable random suprema and conversion of the parameters. The graph interpretation and stochastic limit proofs remain manuscript arguments. Expert review is open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/marks.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The finite check enumerates bond and mark configurations, then computes the law independently using discretized exponential clocks. Integer weights, $q=\log 2$ and integer $s/q$ make every probability rational and every possible end of service integral. The script checks the scale inequalities at high precision and the persistent-weight example over the rationals.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this package for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
