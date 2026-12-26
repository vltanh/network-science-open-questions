# Clique subdivisions just above the random graph transition

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/CliqueSubdivisions/Challenge.lean) · [Comparator](lean/palomar/CliqueSubdivisions/comparator.json)

[Erdős and Rényi (1960), p. 60](../../../questions/erdos1960.5.json) ask for the threshold for a subdivision of $K_k$ at fixed $k>4$. Their subcritical theorem and the supercritical result of [Ajtai, Komlós and Szemerédi](https://doi.org/10.7282/t3-wpp4-ww63) give the leading threshold of $n/2$ edges. The draft gives the limiting distribution on a smaller scale and identifies the exact step of first appearance with high probability.

## The threshold window

Put $D=k-1$. In the uniform labelled graph with $m$ edges and $(2m-n)/n^{1-1/D}\to t$, the claimed limiting probability of a $K_k$ subdivision is

$$
\Pr\!\left\{\operatorname{Pois}\!\left(\frac{(2\max(t,0))^D}{D!}\right)\ge k\right\}.
$$

For $K_5$, take $m=\lfloor n/2+(t/2)n^{3/4}\rfloor$.

| $t$ | Limiting mean | Limiting probability |
| ---: | ---: | ---: |
| $1$ | $2/3$ | $0.000633$ |
| $3/2$ | $27/8$ | $0.251183$ |
| $2$ | $32/3$ | $0.981115$ |

The mean counts vertices of degree at least four in the full 2-core. Expose the edges in uniform random order. Typically the first $K_5$ subdivision appears at the first step with at least five such vertices. The analogous statement holds for every fixed $k>4$. Counts on the different fixed degree scales converge jointly at finite collections of times to independent Poisson processes.

## How the proof works

Let $2m/n=1+\epsilon$ with $\epsilon\to0$ and $g=n\epsilon^3\to\infty$. The independent-edge version uses $p=(1+\epsilon)/n$. The [young giant theorem](https://arxiv.org/abs/0906.1839) supplies high-probability estimates. Exact conditioning on the core vertex set and its internal edge count gives the degree weights needed for the limiting probabilities.

With high probability every simple target of minimum degree at least two on at most $g^{o(1)}$ vertices can be tested by comparing its sorted degrees with those of the core. Each qualifying target can use paths of length at most $(1+o(1))\epsilon^{-1}\log g$. Theorem 1 gives a uniform probability formula for the largest topological clique, including growing orders. Theorem 2 treats first appearances by controlling the bias of the last edge.

Degree comparison alone can fail on deterministic graphs. The octahedral graph has six vertices of degree four. Any five leave at least two missing pairs needing internal vertices and only one other vertex available.

## Reproduction

From this directory use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/exact.py
(cd lean && lake build)
python3 checks/replay.py
```

[Exact checks](checks/exact.py) enumerate small labelled graphs and pairings. The [archive](submission.zip) contains the [Lean project](lean/) at its root. Challenge contains statement placeholders. [Solution](lean/palomar/CliqueSubdivisions/Solution.lean) imports the proofs independently. [Replay](checks/replay.py) audits axioms and compares fresh exports from a trusted build with Lean, Nanoda and verified Con-Ron.

Lean covers the finite graph implications, the replacement bijection, weighted binomial moment bounds, a conditional Poisson limit and the reverse-step identities. The random routing, the asymptotic moment estimates, the joint process and the path estimates are mathematical arguments in the draft. See the [correspondence report](docs/REPORT.md) for the hypotheses and [credits](CREDITS.md) for research roles.
