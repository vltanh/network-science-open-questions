# Lower bounds for occupation tails of weighted walks

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Occupation/comparator.json) · [Credits](CREDITS.md)

[Gillman's question](../../../questions/gillman1998.1.json) concerns the number $T$ of visits to $A$ at times $1,\ldots,n$. Let $P$ be a finite connected weighted walk with stationary law $\pi$, right gap $\varepsilon$ and initial law $q$. Solve $(I-P)g=\mathbf1_A-\pi(A)$ with $\pi g=0$ and put

$$V=\langle g,(I-P^2)g\rangle_\pi,\quad H=\max_{P_{xy}>0}|g_x+g_y|,\quad N_q^2=\sum_x q_x^2/\pi_x.$$

For $V>0$, $0<\delta\le V/(4H)$ and $n\varepsilon\delta^2\ge12N_q^2$, the draft gives

$$\Pr_q[T\ge n(\pi(A)+\delta)]\ge \tfrac14\exp(-20n\delta^2/V).$$

The factor $\varepsilon V$ measures when this matches Gillman's upper bound in exponential scale. It can vanish for an alternating set. Periodicity and the starting support can even preclude an event. A finite exponential tilt gives a positive bound at every attainable threshold. For fixed nondegenerate walks, the moderate deviation coefficient is $1/(2V)$.

The [formal comparison](docs/alignment.md) includes finite probability inequalities, the edge perturbation identities and the final bound conditional on an entropy budget. Its application to walks and the asymptotics are in the manuscript.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/tails.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract [the archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [walk checks](checks/tails.py) use rational transition and occupancy calculations on small graphs and floating point evaluations of logarithms and exponentials. They cover periodicity, weighted and looped examples, initial bias, the equal-mass example and the boundary of the estimate.
