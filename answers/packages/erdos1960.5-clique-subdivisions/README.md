# Clique subdivisions just above the random graph transition

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/CliqueSubdivisions/Challenge.lean) · [Comparator](lean/palomar/CliqueSubdivisions/comparator.json)

[Erdős and Rényi (1960), p. 60](../../../questions/erdos1960.5.json) ask for the threshold for a subdivision of $K_k$ at fixed $k>4$. Their subcritical theorem and the supercritical result of [Ajtai, Komlós and Szemerédi](https://doi.org/10.7282/t3-wpp4-ww63) give the leading threshold of $n/2$ edges. The degree count in the full 2-core gives the limit in the transition window and identifies the very step of first appearance with high probability.

## The threshold window

Put $D=k-1$. In the uniform labelled graph with $m$ edges and $(2m-n)/n^{1-1/D}\to t$, the limiting probability of a $K_k$ subdivision is

$$
\Pr\!\left\{\operatorname{Pois}\!\left(\frac{(2\max(t,0))^D}{D!}\right)\ge k\right\}.
$$

For $K_5$, take $m=\lfloor n/2+(t/2)n^{3/4}\rfloor$.

| $t$ | Limiting mean | Limiting probability |
| ---: | ---: | ---: |
| $1$ | $2/3$ | $0.000633$ |
| $3/2$ | $27/8$ | $0.251183$ |
| $2$ | $32/3$ | $0.981115$ |

The Poisson mean is for vertices of degree at least four in the full 2-core. In uniform edge order, the first $K_5$ subdivision typically appears on the step that supplies the fifth such vertex.

For a fixed simple target of minimum degree at least two and maximum degree $D\ge4$, let $b$ be its number of vertices of degree $D$. With high probability the first subdivision appears when the core first has $b$ vertices of degree at least $D$. This holds simultaneously for fixed finite families. At the different fixed degree scales the counts converge jointly to independent Poisson processes under the time changes in Theorem B.

## How the proof works

Condition on the core vertex set and internal edge count. The conditional degree weights and a comparison with simple graphs give a Poisson product approximation to the entire histogram of degrees from four up. An exploration from the chosen vertices constructs internally disjoint paths. At a first arrival the last edge biases the sample. Reversing the step and counting pivotal deletions bounds this bias.

When $2m/n=1+\epsilon$ with $\epsilon\to0$ and $g=n\epsilon^3\to\infty$, the sorted degrees of the core test every simple target of minimum degree two or more on at most $g^\gamma$ vertices at once, with high probability. Theorem A gives the exponent for a prescribed path length tolerance and the distribution of the largest topological clique. Theorem C gives simultaneous first steps up to a power of $n$ for fixed maximum degree and a normal limit for growing demand.

## Reproduction

From this directory use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/exact.py
(cd lean && lake build)
python3 checks/replay.py
```

[Exact checks](checks/exact.py) enumerate small labelled graphs and pairings. They compare forward and reverse counts for first success, test the subset variance bound and check the histogram formulas. The [archive](submission.zip) contains the [Lean project](lean/) at its root. Challenge contains statement placeholders. [Solution](lean/palomar/CliqueSubdivisions/Solution.lean) imports the proofs independently. [Replay](checks/replay.py) audits axioms and compares fresh exports from a trusted build with Lean, Nanoda and verified Con-Ron.

Lean proves the main distribution for fixed edge counts and independent edges and the simultaneous equality of the first steps for fixed families. The appendices give the direct counting and search arguments for these proofs. See the [correspondence report](docs/REPORT.md) for the scope of the other results, including the hypotheses of the joint and growing-target transfers, and [credits](CREDITS.md) for research roles.
