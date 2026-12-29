# Subadditivity of information from ordered observations

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Posterior/comparator.json) · [Credits](CREDITS.md)

For [the question of Evans, Kenyon, Peres and Schulman](../../../questions/evans2000.7.json), take a positive law on finite alphabets with ordered observations $Y=(Y_1,\ldots,Y_n)$. Suppose that for each target value $x$ the conditional law of $Y$ is positively associated and $y\mapsto\log\Pr(X=x\mid Y=y)$ is submodular. Then

$$I(X;Y)\le I(X;\widetilde Y)\le\sum_i I(X;Y_i),$$

where $\widetilde Y$ draws each coordinate independently given $X$, preserving its conditional marginal. The posterior condition characterizes the stronger comparison with every channel less dependent in conditional supermodular order. The draft treats attractive models with cycles and includes examples separating the assumptions. The distinct [Ising question](../../../questions/evans2000.6.json) for arbitrary observed sets is outside the result.

The [formal comparison](docs/alignment.md) includes the exact order criterion, the Shannon inequality under conditional order, scalar decoupling and the factor criterion. The manuscript gives the induction from association and the graphical applications.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/channels.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract [the archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [channel checks](checks/channels.py) use rational probabilities and floating point logarithms. They exercise crossed perturbations, binary and nonbinary observations, a hidden-spin example, a dependent triangle and the limits of the hypotheses.
