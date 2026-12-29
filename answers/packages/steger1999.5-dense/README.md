# A pointwise threshold and total variation for the Steger–Wormald sampler

[Hexagon preprint](https://hexagonmath.org/abs/2612.11281v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2612.11281v1) · [Paper](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Joint results](checks/Joint.lean) · [Credits](CREDITS.md)

[Steger and Wormald](https://doi.org/10.1017/S0963548399003867) predict that approximate uniformity fails above the square root. The answer depends on the error criterion. At even degrees $d\sim n^{3/5}$, for example, the largest absolute error over events after restarts tends to zero while the largest ratio to uniform probability grows as $\exp((2+o(1))n^{4/5})$.

Suppose $1\le d<n$ and $nd$ is even. Let $N$ count labelled simple $d$-regular graphs on $n$ vertices. Write $A(G)$ for the probability of producing $G$ in one run and $P(G)$ for the probability after independent restarts until success.

| Regime | Conclusion |
| --- | --- |
| $d=O(n^{2/3})$ | $NA(G)\ge\exp(-O(d^3/n^2)-o(1))$ uniformly. The success probability stays bounded away from zero. |
| $d=o(n^{2/3})$ | The success probability tends to one and $P$ tends to uniform in total variation. |
| $\limsup d/\sqrt n<c_*$ | $NA(G)$ and $NP(G)$ tend to one uniformly. |
| $\liminf d/\sqrt n>c_*$, $d\le n/2$ | Some $d$-vertex-connected $G$ has $NP(G)\ge NA(G)\ge\exp(\Omega(d))$. |
| $d\sim c_*\sqrt n$, $d-c_*\sqrt n-c_*^2\log d\to+\infty$ | Some $d$-vertex-connected $G$ has $NA(G)\to\infty$. |

For $D=A$ or $P$ and $M_D=\max_G ND(G)$, the limit of $(\log M_D)/d$ at $d\sim c\sqrt n$ is the variational function $J(c)$ in Section 2.3 for every $c>0$. When $d/\sqrt n\to\infty$ and $d=o(n)$, $\log M_D\sim 2d^3/n$. Every target containing a clique of order $d$ realizes these logarithmic rates.

A change of measure on edge orders recovers a deficit of $d^2/(12n)$ in the log likelihood. The upper bound singles out orders in which almost every remaining point lies in a closed neighbourhood. Counting weighted terminal graphs inside a clique gives matching exponents.

## Formal scope and verification

[EdgeOrders](lean/EdgeOrders/Defs.lean) models uniform choices of legal point pairs, sums over edge orders and constructs extremal graphs. The [joint proof](checks/Joint.lean) uses [RankTilt](../kim2006.2-pointwise/) as its companion. The asymptotic sampler statements assume the regular graph count estimate [of Liebenau and Wormald, p. 2](https://arxiv.org/pdf/1702.08373v3#page=2) through an explicit hypothesis `regularEnumeration`. The finite comparisons and certified decimal bounds need no such input.

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). With the companion package beside this directory, run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/joint.py --all
~~~

This runs the finite tests, builds the Lean projects, audits dependencies and compares fresh [library](lean/palomar/EdgeOrders/comparator.json) and [joint](checks/Joint/comparator.json) exports with Lean, Nanoda and verified Con-Ron. Only the challenge statements use `sorry`. The proofs use the standard axioms of Lean.

For an isolated build, extract [EdgeOrders](submission.zip) and [RankTilt](../kim2006.2-pointwise/submission.zip) into separate empty directories. Append `--orders /path/to/EdgeOrders --tilt /path/to/RankTilt` to the joint command. To check EdgeOrders alone, run `(cd lean && lake build)` and `python3 -B checks/replay.py`.

## Context

[Bayati, Kim and Saberi](https://doi.org/10.1007/s00453-009-9340-1) proved total variation convergence for $d=O(n^{1/2-\epsilon})$. [Wormald's Conjecture 5.1](https://users.monash.edu.au/~nwormald/papers/regsurvey.pdf#page=47) asks about success for every $d\le n/2$. That full range remains open here.

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with research, proofs, writing and verification using [formalize-math-paper](https://github.com/vltanh/formalize-math-paper). The [credits](CREDITS.md) describe automated review. Independent expert review remains open. The Lean project uses [Apache 2.0](lean/LICENSE).
