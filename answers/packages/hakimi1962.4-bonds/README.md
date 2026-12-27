# Bonds in multigraphs with prescribed degrees

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/HakimiBonds/Challenge.lean) · [Comparator](lean/palomar/HakimiBonds/comparator.json)

[Hakimi](../../../questions/hakimi1962.4.json) asks for realizations with the most and fewest cut sets. A cut set is a bond, an inclusion-minimal edge deletion increasing the number of components. The graphs have labelled vertices, no loops and arbitrary parallel multiplicities. Connectivity is optional. Only the underlying simple support matters for the count $\beta$.

## The minimum

The [minimum](docs/paper.pdf#page=4) equals the least number of adjacent pairs. An optimal support consists of trees and unicyclic components with a triangular cycle, and among such supports the most tree components give the minimum. For sum $2m$ and maximum degree $D$, assume $D\le m$. Compute the minimum by packing disjoint tree lists while leaving a realizable remainder. The [subset algorithm](docs/paper.pdf#page=5) takes $O(3^n)$ time up to polynomial factors in the input length. Grouping equal demands gives polynomial time at a fixed number of distinct degrees.

If connectedness is required, [balance the block orders](docs/paper.pdf#page=8) at the greatest attainable block count. Sum $\binom{v}{2}$ over these orders $v$. All extremizers have these block orders and every block must be outerplanar. The block-count formula uses [the related research draft](https://github.com/vltanh/network-science-open-questions/blob/fbf10173c5a721127f43129455646dadacfa1ead/answers/packages/hakimi1962.6-separable-parts/docs/paper.pdf#page=2).

## The maximum

[Reserve](docs/paper.pdf#page=11) one copy on every pair outside a missing graph $F$. If $F$ has $t$ edges and degrees $\delta_i$, require

$$
0\le d_i+1-n+\delta_i\le m-\binom n2+t.
$$

Maximize $\beta(K_n-F)$ under this test. Every residual completion of any optimum gives a maximizing realization. All maximizers occur this way. A largest support can [lose a linear factor](docs/paper.pdf#page=27) in the bond count.

Write $a$ for the [lower bound](docs/paper.pdf#page=2) on the number of missing pairs. The [cap](docs/paper.pdf#page=13) $t\le3a$ suffices to find an optimizer. If $n\ge9$, $d_1\ge n-3$ and $a\le n-1$, the [dense formula](docs/paper.pdf#page=19) uses a bounded list of components and integer inequalities. There are [exact tests for complete multipartite supports](docs/paper.pdf#page=22) and [tree formulas near a large hub](docs/paper.pdf#page=24). Finding a maximum is fixed-parameter tractable in $a$, in $m-D$ or in the scaled deficit defined on page 2. A general polynomial-time bound remains open.

## Computation

The [Python module](checks/bonds.py) accepts degrees in label order. The function **optimum** returns a count and a dictionary mapping pairs of zero-based indices to positive multiplicities. An empty admissible family gives **None**. From the package root, try

~~~python
from checks.bonds import optimum

degrees = [2, 2, 2, 2, 4]
low, witness = optimum(degrees)
high, other = optimum(degrees, maximize=True)
assert (low, high) == (3, 7)
assert optimum(degrees, connected=True)[0] == 6
~~~

The implementation uses multiplicity vectors for the unrestricted minimum. For the maximum it tests the dense and hub cases, then searches bounded missing graphs or graphs away from a hub. The additional general algorithm parameterized by the scaled deficit is in the manuscript. For large instances outside the special families, enumeration and direct counting can be exponential.

## Checks

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [archive](submission.zip) contains the Lean project at its root. The [replay](checks/replay.py) audits the proof library and compares fresh exports of Challenge and Solution using Lean, Nanoda and verified Con-Ron. See [statement correspondence](docs/REPORT.md) for formal scope and [credits](CREDITS.md) for sources and roles.
