# Mayer ratios and the high-activity pressure of hard spheres

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Lean statements](lean/palomar/MayerRatios/Challenge.lean) · [Comparator](lean/palomar/MayerRatios/comparator.json)

[Riddell and Uhlenbeck](../../../questions/riddell1953.1.json) ask how the coefficients of the activity and density series behave at high orders and whether hard spheres have a transition. The draft gives a **partial answer**. It leaves open the unconditional virial asymptotic in three dimensions and the existence of freezing.

## Activity coefficients

For a bounded symmetric hard exclusion with a neighbourhood of the origin and null boundary, the Mayer coefficients satisfy

$$
\frac{b_{n+1}}{b_n}=-R_M^{-1}\left(1+O\left(\frac{\log n}{\sqrt n}\right)\right).
$$

Theorem 1 gives finite upper and lower bounds on the radius $R_M$. The pressure has just one singularity on the circle, at $-R_M$. For three-dimensional balls of excluded volume $C$, Section 4 gives $CR_M<3/5$ using the upper bound on $B_5$ from the [virial sign draft](https://github.com/vltanh/network-science-open-questions/blob/27dfe2dd311a3197395f08d3507269cf206ad0fa/answers/packages/riddell1953.3-virial-signs/docs/paper.pdf). Theorem 2 bounds the absolute tail at the radius by $O(N^{-3/4})$. A two-sided power law $|b_n|R_M^n\asymp n^{-\theta}$ would require $7/4\le\theta\le5/2$.

## Physical pressure and density coefficients

For unit diameter in three dimensions write $p(t)=P(e^t)$, with pressure in thermal units. Theorem 3 gives

$$
\frac{p(t)}{\sqrt2}=t-3\log t+\gamma-3+O(t^{-1/12}\log^2t).
$$

Here $\gamma$ is a limit of logarithmic volumes per site for periodic close packings. The thermodynamic limit comes first. Theorem 17 bounds the error of fitting a close packing to a stationary Gibbs configuration. On a fixed ball of radius at least two the error has scale $1/t$ in probability.

Let $a_j=B_{j+1}(\sqrt2)^j$. If the physical pressure is real analytic at all positive activities, a one-sided bound on $a_j$ forces its Cesàro mean to tend to three and fixes the sum of $\sum_{j\ge1}(a_j-3)/j$. Theorem 4 allows a weaker condition on interval sums. Corollary 16 gives finite tests for a pressure singularity. It uses order-five and order-six inequalities from the [virial sign draft](https://github.com/vltanh/network-science-open-questions/blob/27dfe2dd311a3197395f08d3507269cf206ad0fa/answers/packages/riddell1953.3-virial-signs/docs/paper.pdf). If $P$ is real analytic on $0<z<e^{108}$, the weighted deficit $\sum_{j\ge6}(3-a_j)_+(84/85)^{3j}/j$ exceeds $0.030$. A test at activities below $e^{46}$ uses additional lower bounds at orders six through eight as hypotheses.

## Verification

Run the arithmetic and combinatorial checks from this directory with Python 3.11 or later and assertions enabled. They use the standard library. The [report](docs/REPORT.md) describes their scope, the mathematical inputs and the Lean implications.

```sh
sha256sum -c MANIFEST.sha256
python3 checks/trees.py
python3 checks/projection.py
python3 checks/geometry.py
python3 checks/entropy.py
```

The [archive](submission.zip) contains the Lean project at its root. The challenge declares the target statements with placeholders. The [solution](lean/palomar/MayerRatios/Solution.lean) imports the proofs independently. Use the [pinned Lean toolchain](lean/lean-toolchain) and a trusted local build for the [axiom audit and comparator replay](checks/replay.py).

```sh
(cd lean && lake build)
python3 checks/replay.py
```

[Credits](CREDITS.md) identify the research and verification roles.
