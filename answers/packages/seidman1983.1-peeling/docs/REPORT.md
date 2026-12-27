# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/FrontierDepth) · [Challenge](../lean/palomar/FrontierDepth/Challenge.lean) · [Solution](../lean/palomar/FrontierDepth/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Model

In [Defs](../lean/FrontierDepth/Defs.lean), `core G k` is the union of the vertex sets inducing minimum degree at least $k$. [Pieces](../lean/FrontierDepth/Pieces.lean) proves `mem_core_iff_piece`, the equivalence with membership in a maximal connected induced subgraph of that minimum degree. This identifies the union $G_k$ in [Seidman, pp. 272 and 277](https://doi.org/10.1016/0378-8733(83)90028-X). The manuscript writes it as $C_k$.

The set `frontier G k` uses the original graph. The `shell` field of `Occurs` imposes membership in $C_{k-1}$ when the flag is true. The image lies outside $C_k$ in both cases. Each prescribed edge has to occur, and extra edges are allowed. The map on pattern vertices is injective. A path of length $t$ has $t+1$ vertices. Each contact is a distinct neighbor in $C_k$ for that vertex. Different vertices may share contacts.

For $k\ge1$, `rounds G k` is $i_{k-1}$, the least time at which simultaneous deletion of vertices of degree less than $k$ reaches $C_k$ from $C_{k-1}$. The final unchanged step is excluded. This uses the threshold of the appendix on pp. 285 and 286. Equality of degrees alone on p. 280 would omit vertices falling below $k-1$. At $k=0$ natural subtraction makes both core indices zero.

The predicate `Sharp` gives a lower bound over all finite hosts and a witness on the disjoint sum of a clique of order $k+1$ and the pattern vertex set. Every clique vertex lies in the target core and every pattern vertex lies in its frontier. The pattern is induced in the witness.

## Claims

The table uses the namespace `FrontierDepth`. Comparison targets have the same name in `FrontierDepthChallenge`. The [axiom audit](../lean/scripts/Audit.lean) covers the library and Solution.

| Result | Declaration | Argument | Comparison target |
| --- | --- | --- | --- |
| Lemma 1 | `stabilizes` | Strict decrease until reaching the greatest fixed point | Library |
| Theorem 2 | `comparison` | Lift weighted feasible sets and survivor sets to the host | Yes |
| Theorem 3 | `optimum` | Attach the pattern to a clique and realize the extinction time | Yes |
| Lemma 4 | `interval` | Surviving path vertices at round $r$ satisfy $r\le x$ and $x+r\le t$ | Library |
| Lemma 5 | `pathImpossible` | Too many guaranteed contacts force the whole path into the target | Yes |
| Theorem 6 | `pathOptimum` | Compute the duration in all feasible cases with positive quota | Yes |
| Corollary 7 | `higher` | Ordinary contacts for $k\ge4$ | Yes |
| Corollary 8 | `supported` | At least $k-2$ contacts and $t>0$ for $k\ge3$ | Yes |

[Comparison](../lean/FrontierDepth/Comparison.lean) allows nonnegative quotas in the necessary condition. For the extremum use positive quotas, as every frontier vertex has a contact. [Host](../lean/FrontierDepth/Host.lean) gives the step and core identities. In [Attainment](../lean/FrontierDepth/Attainment.lean), `attachment_step` shows why increasing a low quota to reach full degree $k-1$ preserves every update at threshold $k$. The identity `witness_round` holds at every round. It gives the pointwise attainment in the manuscript.

[Line](../lean/FrontierDepth/Line.lean) handles path degrees and the interval calculation. [Paths](../lean/FrontierDepth/Paths.lean) uses the formula `pathValue` only in the feasible range. In particular at $t=0$ and $q=k-2\ge1$ the minimum is the flag, interpreted as zero or one. At $t=0$ and $q=k-1\ge1$ it is always one.

## Tests and evidence

[The executable checks](../checks/peeling.py) compare iterative deletion with direct unions of qualifying subsets on all simple patterns through order four, with thresholds from two to five and each quota from one to $k-1$. They compare complete survivor sequences with the clique constructions. On all labelled graphs of order six they test frontier subsets, edge omissions and positive contact quotas at thresholds two through four. Path tests cover zero length, both parities, long paths, unattainable contact requirements and both frontier readings.

[Seidman, Proposition 5](https://doi.org/10.1016/0378-8733(83)90028-X) gives the necessary degeneracy condition. Proposition 6(b) bounds $i_2$ from paths on the frontier of $G_3$. [Batagelj and Zaveršnik, Theorem 2.1 and Corollary 2.2](https://arxiv.org/abs/cs/0202039v1) give core computation and nesting for a monotone property. Their [published treatment](https://doi.org/10.1007/s11634-010-0079-y) considers algorithms for such properties. [Baxter et al.](https://doi.org/10.1103/PhysRevE.83.051134) study heterogeneous thresholds and percolation. The [onion decomposition](https://doi.org/10.1038/srep31708) records successive deletion layers. Step 6 of the [algorithm](https://arxiv.org/abs/1510.08542v2) selects all vertices at or below the current shell threshold.

In [Liu et al., Section 3.1](https://doi.org/10.1145/3725332), the frontier is the current deletion set in a parallel algorithm. [Gao and Molloy](https://arxiv.org/abs/1501.02695v5) study stripping from random hypergraphs. [Blin et al.](https://arxiv.org/abs/2611.21511v1) give distributed complexity bounds. The [core-number sequence question](../../../../questions/van-koevering2021.3.json) specifies core numbers and asks for extremal graph sizes. Here the input is a prescribed subgraph in the external neighborhood of the target core.

The literature search on 27 December 2026 covered citing papers, arXiv, GitHub, Lean community discussions, Palomar, Zenodo and DataCite. It located no direct determination of the frontier minimum. Literature coverage and interpretation of the question are separate from the formal claims.
