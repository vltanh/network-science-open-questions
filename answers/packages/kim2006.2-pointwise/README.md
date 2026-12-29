# A pointwise threshold and total variation for the Steger–Wormald sampler

[Hexagon preprint](https://hexagonmath.org/abs/2612.11281v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2612.11281v1) · [Paper](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Joint results](../steger1999.5-dense/checks/Joint.lean) · [Credits](CREDITS.md)

[Kim and Vu, §9](https://doi.org/10.1007/s00493-006-0037-7) ask how far one can extend pointwise uniformity beyond the cube root. The threshold for the Steger–Wormald sampler is $c_*\sqrt n$, with $0.95481750<c_*<0.95481752$. If one allows an exceptional set of vanishing uniform and output mass, uniform relative error tends to zero throughout $d=o(n^{2/3})$.

Suppose $1\le d<n$ and $nd$ is even. Let $N$ count labelled simple $d$-regular graphs on $n$ vertices. Write $A(G)$ for the probability of producing $G$ in one run and $P(G)$ for the probability after independent restarts until success.

| Regime | Conclusion |
| --- | --- |
| $d=O(n^{2/3})$ | $NA(G)\ge\exp(-O(d^3/n^2)-o(1))$ uniformly. The success probability stays bounded away from zero. |
| $d=o(n^{2/3})$ | The success probability tends to one and $P$ tends to uniform in total variation. |
| $\limsup d/\sqrt n<c_*$ | $NA(G)$ and $NP(G)$ tend to one uniformly. |
| $\liminf d/\sqrt n>c_*$, $d\le n/2$ | Some $d$-vertex-connected $G$ has $NP(G)\ge NA(G)\ge\exp(\Omega(d))$. |
| $d\sim c_*\sqrt n$, $d-c_*\sqrt n-c_*^2\log d\to+\infty$ | Some $d$-vertex-connected $G$ has $NA(G)\to\infty$. |

For $D=A$ or $P$ and $M_D=\max_G ND(G)$, the limit of $(\log M_D)/d$ at $d\sim c\sqrt n$ is the variational function $J(c)$ in Section 2.3 for every $c>0$. When $d/\sqrt n\to\infty$ and $d=o(n)$, $\log M_D\sim 2d^3/n$. Every target containing a clique of order $d$ realizes these logarithmic rates.

The upper bound separates nearly blocked orders from the smooth part of the likelihood. Prescribed-rank estimates and quadratic exponential moments control the smooth part. In the exceptional orders, residual degree $j$ carries weight $1/(j!)^2$ from counting simple graphs and their completions. Optimizing the generating series gives $c_*$.

## Formal scope and verification

[RankTilt](lean/RankTilt/Defs.lean) controls the change of measure, the moment estimates and the variational problem. The [joint proof](../steger1999.5-dense/checks/Joint.lean) uses [EdgeOrders](../steger1999.5-dense/) as its companion. The asymptotic sampler statements assume the regular graph count estimate [of Liebenau and Wormald, p. 2](https://arxiv.org/pdf/1702.08373v3#page=2) through an explicit hypothesis `regularEnumeration`. The finite comparisons and certified decimal bounds need no such input.

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). With the companion package beside this directory, run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B ../steger1999.5-dense/checks/joint.py --all
~~~

This runs the finite tests, builds the Lean projects, audits dependencies and compares fresh [library](lean/palomar/RankTilt/comparator.json) and [joint](../steger1999.5-dense/checks/Joint/comparator.json) exports with Lean, Nanoda and verified Con-Ron. Only the challenge statements use `sorry`. The proofs use the standard axioms of Lean.

For an isolated build, extract [RankTilt](submission.zip) and [EdgeOrders](../steger1999.5-dense/submission.zip) into separate empty directories. Append `--orders /path/to/EdgeOrders --tilt /path/to/RankTilt` to the joint command. To check RankTilt alone, run `(cd lean && lake build)` and `python3 -B checks/replay.py`.

## Context

[Kim and Vu](https://doi.org/10.1007/s00493-006-0037-7) obtained pointwise bounds for $d\le n^{1/3-\epsilon}$. [Kryven, Versendaal and de Vries](https://arxiv.org/abs/2608.07239v1) study more general degree sequences with local constraints. The additive width of the pointwise transition near $c_*\sqrt n$ remains open here.

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with research, proofs, writing and verification using [formalize-math-paper](https://github.com/vltanh/formalize-math-paper). The [credits](CREDITS.md) describe automated review. Independent expert review remains open. The Lean project uses [Apache 2.0](lean/LICENSE).
