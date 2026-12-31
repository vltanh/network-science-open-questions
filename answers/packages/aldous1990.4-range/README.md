# Aldous's range conjecture and Poisson bounds for local times

[Hexagon preprint](https://hexagonmath.org/abs/2612.11100v2) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2612.11100v2) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal statements](docs/alignment.md) · [Lean project](lean) · [Comparator](lean/palomar/RangeTail/comparator.json)

For any stationary reversible chain on $n$ states, let $C_m$ be the number of distinct states in the first $m$ observations, including the initial one. For each $\varepsilon>0$, there is $c_\varepsilon>0$ such that for all sufficiently large $n$,

$$\Pr\left(\exists m\ge1,\ C_m>(1+\varepsilon)n(1-e^{-m/n})\right)\le e^{-c_\varepsilon n}.$$

For symmetric matrices this holds from every initial law, answering [Aldous's Conjecture 14](https://doi.org/10.1137/0403039). The same is true on simple graphs. A biased path shows why the general reversible case needs control of the initial law.

Let $N_v(m)$ count visits to state $v$, and let $Z_s$ be Poisson of mean $s$. Except with exponentially small probability, the inequality

$$\sum_v f(N_v(m))\le (1+\varepsilon)n\,\mathbb E f(\min\{m,Z_{m/n}\})$$

holds simultaneously for every $m$ and every nondecreasing concave sequence $f$ with $f(0)=0$. These estimates allow any deterministic splitting of the observations among independent stationary copies of the same chain.

For fixed state-dependent rewards with unit increments bounded by one, the optimal value to linear accuracy for $m=O(n)$ is the maximum of the sum of Poisson expectations over allocations of total mean $m$. An independent sampling law attains this value to the same accuracy. The [formal correspondence](docs/alignment.md) gives the finite statements and the change-of-law bound.

## Proof and related work

Mark the last visits needed to fill bounded caps. Reversibility bounds the cost of discarding large predictions at those visits by charging actual returns over twice the prediction lag. A Poisson shortage potential compares retained counts with their predicted totals. Histograms of a small subset of predictions give deterministic approximations to the totals, allowing simultaneous concentration. A pointwise estimate removes the restriction on cap size.

[Dubroff and Kahn](https://doi.org/10.1214/24-AOP1699) prove exponential rarity of full coverage in linear time. The range bound identifies the extremal fraction visited. For the exponent in [their Question 1.8](https://arxiv.org/pdf/2109.01237#page=3), the optimal value for $n+o(n)$ observations is $\log 2$. With exactly $n\ge3$ observations, the maximum probability of full coverage among stationary reversible walks is $2^{2-n}$. Simple random walk on a cycle is the unique maximizer up to relabelling. A product in each direction of time gives the sharp bound and a stability estimate. The [manuscript](docs/paper.pdf) compares the stationary full-cover results of [Goel](https://hexagonmath.org/abs/2612.00837v2), [Rozhoň](https://hexagonmath.org/abs/2612.08277v1) and [Peronvuo](https://hexagonmath.org/abs/2612.09398v1), and the multiple-walk literature.

## Verification

Run from this directory with Python 3.11 or later and the [pinned toolchain](lean/lean-toolchain).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/predictions.py
python3 -B checks/coverage.py
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For an independent build extract [the Lean archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` here. The replay audits axioms and compares fresh exports using Lean, Nanoda and verified Con-Ron. The expected statement placeholders are confined to [Challenge](lean/palomar/RangeTail/Challenge.lean).

[Prediction checks](checks/predictions.py) use exact rational arithmetic to test conditional identities on prefixes and suffixes, including restart windows, periodic chains and zero stationary weights. They check marked losses, return charges and histogram rounding. [Target checks](checks/coverage.py) enumerate visits to prescribed sets and test the stability inequality on reversible examples. [Product checks](checks/verify.py) cover auxiliary discovery and survival estimates. See [credits](CREDITS.md) for the research and verification record.
