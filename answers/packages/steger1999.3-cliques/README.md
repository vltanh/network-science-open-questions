# Clique packings and exceptional probabilities in the Steger–Wormald sampler

[Paper](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Proof correspondence](docs/alignment.md) · [Graph statements](checks/Pack/Challenge.lean) · [Credits](CREDITS.md)

[Steger and Wormald, §3.6](https://doi.org/10.1017/S0963548399003867) ask which targets occur much more or less often than most regular graphs. Their proposed $K_d$ components give degree $d-1$. At degree $d$ use $K_{d+1}$. For $n=(d+1)^2$, the extreme likelihood theorem of [Vu-Le, Hexagon 2612.11281v1](https://hexagonmath.org/abs/2612.11281v1) gives the clique union a probability ratio exponential in $d$ while most ratios tend to one.

The draft studies the logarithmic question in §10 of that preprint. Let $P(G)$ denote the sampler probability after independent retries and $N$ the number of labelled simple regular targets. If $d/\sqrt n\to c\in(0,\infty)$ and $G$ contains $b$ edge-disjoint copies of $K_d$, the paper gives

$$
 NP(G)\ge a_n+\kappa b\exp\{\theta_*(d-c_*\sqrt n-c_*^2\log d)\},
 \qquad a_n\to1,\quad\kappa>0.
$$

The final edge can belong to just one of the cliques. On the orders that contribute to the terminal estimate for that clique, the start of the terminal segment has very few available pairs. This leaves enough weight to add the clique contributions to the smooth baseline.

For $c_*=0.9548175\ldots$ and $\theta_*=2.3967104\ldots$, put $\beta=c_*^2-1/\theta_*=0.4944379\ldots$. With $d-c_*\sqrt n=(3/4)\log d+O(1)$, clique unions and maximally connected examples have $NP(G)\to\infty$ although $d-c_*\sqrt n-c_*^2\log d\to-\infty$. The bound does not locate the sharp additive threshold.

## Proofs and replay

The [standalone comparison](lean/palomar/CliquePacking/comparator.json) covers the numbered estimates. The [graph comparison](checks/Pack/comparator.json) checks the main theorem. The probability statement assumes the [regular enumeration formula of Liebenau and Wormald, p. 2](https://arxiv.org/pdf/1702.08373v3#page=2). The finite construction is unconditional. Integer rounding and specialization of the earlier likelihood theorem are manuscript deductions. Expert review remains open.

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). Run from this directory with the companion projects beside it.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/examples.py
(cd lean && lake build)
python3 -B checks/replay.py
python3 -B checks/pack.py
~~~

The [pinned companion sources](https://github.com/vltanh/network-science-open-questions/tree/177295240152f36493e7ffe6645085bc489aed50/answers/packages) are [EdgeOrders](../steger1999.5-dense/), [RankTilt](../kim2006.2-pointwise/) and [Joint.lean](../steger1999.5-dense/checks/Joint.lean). The graph replay verifies the input source hashes, builds the libraries, audits the graph axioms and compares fresh exports with Lean, Nanoda and verified Con-Ron. For the earlier projects' own comparisons run `python3 -B ../steger1999.5-dense/checks/joint.py --all`.

For isolated verification, extract [CliquePacking](submission.zip), [EdgeOrders](../steger1999.5-dense/submission.zip) and [RankTilt](../kim2006.2-pointwise/submission.zip) into separate empty directories. Use the following paths for the directory roots. The graph statements, proof and comparator live in this package under [checks](checks/).

~~~sh
(cd /path/to/CliquePacking && lake build)
python3 -B checks/replay.py /path/to/CliquePacking
python3 -B checks/pack.py --packing /path/to/CliquePacking \
    --orders /path/to/EdgeOrders --tilt /path/to/RankTilt
~~~

The library uses the [Apache 2.0 license](lean/LICENSE).
