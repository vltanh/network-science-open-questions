# Exclusion from a fixed start under a change of speed

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/FasterClock/comparator.json) · [Credits](CREDITS.md)

[Diaconis and Saloff-Coste](../../../questions/diaconis1993.5.json) ask for a fixed-start version of a bound on mean variation distance. For the continuous-time degree rule the draft gives

$$
\max_B\|H_t(B,\cdot)-\pi\|_{\rm TV}\le\sqrt e\,e^{-c/2},
\qquad
t\ge\frac{r d_r\Delta_0}{2n}(\log n+c).
$$

The stationary law weights a set by its total degree. Uniform stationarity fails on a three-vertex path with one particle. The complete graph at half filling forces the leading coefficient, and the single edge forces the exponential rate in the offset.

The draft proves a general estimate for state-dependent acceleration. At a deterministic time of the base chain, the accelerated chain has a random remaining time. A bound over that entire interval allows the base heat estimate to be used from every starting state, including on irregular graphs.

Lean checks the finite analytic estimates, the integral inequality for the random remaining time and the combined bound under the spectral hypotheses. The [correspondence](docs/alignment.md) identifies the stochastic, graph and spectral arguments in the manuscript.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. Run from this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/clock.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

To replay from the [archive](submission.zip), extract it into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. The replay compares Lean exports and runs Lean, Nanoda and verified Con-Ron.

The [checks](checks/clock.py) use rational arithmetic for the path comparison, generator normalization, reversibility and commutation. The numerical heat check uses uniformization and repeated squaring. Cases include loops, irregular graphs, every particle number on small graphs and accelerated clocks with a large range of speeds.
