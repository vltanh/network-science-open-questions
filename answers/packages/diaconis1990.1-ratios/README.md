# Ordered likelihood ratios on a single Markov trajectory

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/RatioOrbit/comparator.json) · [Credits](CREDITS.md)

[Diaconis and Fill](../../../questions/diaconis1990.1.json) ask whether a decreasing likelihood ratio to stationarity at every time from one start forces preservation from every decreasing start. The answer is negative by [Fill and Kahn](https://doi.org/10.1214/12-AAP886), equations (4.1) and (4.4). A symmetric path kernel can have a monotone square and fail monotonicity itself. A bottom start that is still ordered at time one then stays ordered at both parities.

The draft characterizes weak and strict bottom trajectories on three states under reversibility. For strict order at every positive time, three states suffice in general and four are necessary and sufficient among lazy reversible chains. The examples have positive symmetric transition matrices. A fixed positive lazy symmetric kernel permits first failure at any prescribed time beyond the first, even with positive strictly decreasing starts.

Lean proves the algebraic tests, kernel properties, trajectory and failure statements, and arbitrary delay for weakly decreasing starting laws. The [correspondence](docs/alignment.md) specifies the probabilistic interpretations and perturbation arguments in the manuscript.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. Run from this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/ratios.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

To replay from the [archive](submission.zip), extract it into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. The replay compares Lean exports and runs Lean, Nanoda and verified Con-Ron. The [exact checks](checks/ratios.py) use rational forward transitions, including nonuniform stationary weights, equality cases, the positivity threshold and delayed failures with positive starts.
