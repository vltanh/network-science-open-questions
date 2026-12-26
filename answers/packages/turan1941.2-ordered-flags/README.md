# Uniform Ramsey bounds from ordered flags

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/OrderedFlags/Challenge.lean) · [Comparator](lean/palomar/OrderedFlags/comparator.json)

[Turán’s question](../../../questions/turan1941.2.json) asks how large a clique is guaranteed in a graph on $n$ vertices if every $d$ vertices span an edge. For $2\le d<n$ the answer is $\max\{t:R(d,t)\le n\}$. The general determination remains open.

## A finite bound for growing clique size

Let $D=d-1\ge2$, $t\ge1$ and $L=\lfloor\log_2\max\{2,t/D\}\rfloor$. Then

$$
 R(D+1,t)>\frac{t^D}{2^{8D}(32D L^2)^{D-1}} .
$$

For each nonnegative integer $n$ at most the right hand side, a graph on $n$ vertices has no independent $d$-set and no clique of order $t$. A separate finite criterion permits direct optimization of the field size. For instance, dimension eight over a field of order $2^{27}$ gives $R(9,2^{42})>2^{199}$.

The proof uses affine flags in [Bradač’s incident flag graph](https://arxiv.org/abs/2605.28793v3). Weights on possible future columns decrease as linear constraints accumulate. At each position a product over rank thresholds bounds the number of available extensions. The result makes the dependence on $D$ explicit while preserving the power $t^D$. For $d\ge4$ and $t/d\to\infty$, [Chen’s preprint](https://hexagonmath.org/pdf/2612.08221v1#page=3) gives sharper asymptotic estimates with unspecified constants. The [comparison](docs/REPORT.md#prior-work) distinguishes these estimates from the arbitrary-order bound below.

## Distinct flags

In projective dimension $D$ over a field of order $q$, each flag consists of a point and a hyperplane containing it. Join two flags when the earlier hyperplane contains the later point and the later hyperplane misses the earlier point. In every ordering of distinct flags,

$$
 18(q-1)^2\alpha(G)\le(65D-94)(q^{D+1}-1)q .
$$

For $D=4$ the graph on all flags is $K_5$-free with independence number below $37q^4$. The [construction of Kandasamy, Zhou and Segal](https://arxiv.org/abs/2610.06969v2) orders the flags by point and gives a bound below $600q^4$. Both estimates yield constructive exponent $7/4$.

## Reproduce the checks

From this directory, with Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/flags.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the files of `lean/` at its root. Extract into an empty directory for a separate build using the [pinned dependencies](lean/lake-manifest.json). [Challenge](lean/palomar/OrderedFlags/Challenge.lean) holds the statement placeholders. [Solution](lean/palomar/OrderedFlags/Solution.lean) imports the proofs independently.

[Replay](checks/replay.py) audits axiom dependencies, including private helpers, then compares fresh Challenge and Solution exports from the trusted local build using Lean, Nanoda and verified Con-Ron. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

See [credits](CREDITS.md) for research and verification roles.
