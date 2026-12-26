# Component profiles at every edge density

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/FixedEdges/Challenge.lean) · [Comparator](lean/palomar/FixedEdges/comparator.json)

[Erdős and Rényi (1959)](../../../questions/erdos1959.1.json) ask for the largest order, the total component count and the typical structure of a graph drawn uniformly with $m$ edges on $n$ labels. The profile lists the number of components with each possible order and edge count. It determines all these statistics. Given the profile, assign the labels uniformly to the blocks and sample independent uniform connected graphs within them.

## A law for arbitrary edge sequences

[Theorem 1](docs/paper.pdf) gives one formula for all $0\le m\le\binom n2$. It keeps exact tree and unicyclic counts and uses asymptotic connected graph counts for components with more edges than vertices. Its relative error tends uniformly to zero on a set of profiles of probability tending to one. After normalization its total variation error tends to zero uniformly in $m$.

Write $d=2m/n$, $w=n^{1/3}(d-1)$, $K$ for the component count and $S=K-n+m$ for total surplus.

| Range | Joint approximation |
| --- | --- |
| $w\to-\infty$ | For $m\to\infty$ the largest orders come from independent Poisson tree counts. An independent Poisson number of unicyclic components supplies $S$. For $m=o(\sqrt n)$ the graph is a matching with isolates with high probability. |
| Bounded $w$ | Round the marked Brownian excursion lengths on scale $n^{2/3}$. Use an independent Poisson variable of mean $(\log n)/6$ for $S$. |
| $w\to+\infty$ and bounded $d$ | Round a Gaussian pair for the giant's order and excess. Add one and the independent outside unicyclic count to that excess to obtain $S$. |
| $d\to\infty$ | Outside the giant the whole forest has asymptotically independent Poisson tree counts. Their sum approximates $K-1$ and their total order approximates $n-L_1$. |

The approximation of the largest orders concerns any fixed number of ranks. The [draft](docs/paper.pdf) states the parameters, the lattice conventions and the full profile formula. Corollary 8 gives the probability of one nontrivial component with isolates for every sequence $m\to\infty$.

## Exact checks

For $G(6,3)$ the counts of graphs by largest order $L_1$ and total count $K$ are as follows.

| $(L_1,K)$ | Component structure | Count |
| --- | --- | ---: |
| $(2,3)$ | Matching | 15 |
| $(3,3)$ | A path of order three, an edge and an isolate | 180 |
| $(3,4)$ | A triangle and isolates | 20 |
| $(4,3)$ | A tree of order four and isolates | 240 |

[The computation](checks/profiles.py) compares the entire profile formula with exhaustive graph enumeration through order six. It checks the curvature identities with rational arithmetic and illustrates the critical factorial intensities numerically.

From this directory use Python 3.11 or later and the toolchain in [lean-toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/profiles.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the [Lean project](lean/) at its root. [Challenge](lean/palomar/FixedEdges/Challenge.lean) has statement placeholders. [Solution](lean/palomar/FixedEdges/Solution.lean) imports the proofs independently. [Replay](checks/replay.py) checks axiom dependencies and compares fresh exports from a trusted local build with Lean, Nanoda and verified Con-Ron.

Lean proves the exact profile law, the sparse limits, the product and total variation bounds including their convergence implications, and the saddle point identities. The analytic proofs for the other regimes and the estimates establishing the hypotheses of the uniform comparison are in the manuscript. See [statement correspondence](docs/REPORT.md) for the precise scope and [credits](CREDITS.md) for research roles.
