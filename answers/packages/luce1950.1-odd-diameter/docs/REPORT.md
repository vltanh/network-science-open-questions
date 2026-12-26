# Odd diameter and the formal statements

[Luce, equation (3), p. 173](https://doi.org/10.1007/BF02289199) concerns a positive upper budget on walks, including self distances. The graph is simple and loopless, and opposite arcs may coexist. The [published example](../../../literature--luce1950.1.json) disproves the inequality. The [directed chain draft](../../luce1950.2-directed-kernels/docs/paper.pdf#page=6) gives the range of validity over all graphs at prescribed order and budget.

## Published results and the claim

[Gol’dberg](https://www.mathnet.ru/eng/dan32591) gives $2(m-1)\le D(p-m+1)$ for a strong digraph with $p>m$. The [flower and circular constructions](https://doi.org/10.1016/0095-8956(79)90042-X) attain this in some ranges. [Znám, p. 184](https://gdz.sub.uni-goettingen.de/download/pdf/PPN312899653_0024/PPN312899653_0024.pdf#page=187) includes the first exceptional triangle and conjectures size formulas. The draft characterizes exactly when a flower is optimal at odd diameter at least five. Its [inverse formula](paper.pdf#page=11) and the numerical lower endpoint for the [arc spectrum](https://github.com/vltanh/network-science-open-questions/blob/aeab0106c9916fdd082742e3239e4b38581087a6/answers/packages/luce1950.3-positive-diameter/docs/paper.pdf#page=10) follow from the minimum.

## Lean correspondence

The [definitions](../lean/OddDiameter/Defs.lean) use adjacency rows on a finite type. `Within` requires positive length and `Ordinary` permits empty walks. `Budget` combines the positive hypothesis with the ordinary alternative restricted to $n+1<m$. When needed, $n<m$ and looplessness are separate hypotheses. The excess is $r=p-m$ by `excess_size`. The targets in [Solution](../lean/palomar/OddDiameter/Solution.lean) use the namespace `OddDiameterChallenge`. The [metadata](../lean/palomar/OddDiameter/formalization.yaml) maps each target to the text.

| Manuscript | Proof location |
| --- | --- |
| Flower | [Flower](../lean/OddDiameter/Flower.lean) builds the graph on a center and finite indexed paths. [Sharp](../lean/OddDiameter/Sharp.lean) proves `attain` at the required order and arc count. The target states the upper budget. Exact diameter follows from the largest petals on page 2. |
| Equation (2) | [Search](../lean/OddDiameter/Search.lean) constructs shortest paths. [Balance](../lean/OddDiameter/Balance.lean) proves `run_bound` and a weighted identity. |
| Lemmas 4 to 7 at $s=k$ | [Groups](../lean/OddDiameter/Groups.lean) partitions the vertices by the first child after the run. [Free](../lean/OddDiameter/Free.lean) gives forks and a second terminal. [Reserve](../lean/OddDiameter/Reserve.lean) deducts $k-1$ from the charge at a predecessor. [Compare](../lean/OddDiameter/Compare.lean) bounds the charge for full successors. [Long](../lean/OddDiameter/Long.lean) proves `terminal_comparison` and `either_run`. |
| Proposition 10 | [Leaves](../lean/OddDiameter/Leaves.lean) constructs labels by removing leaves and isolated vertices. [Direct](../lean/OddDiameter/Direct.lean), [Relay](../lean/OddDiameter/Relay.lean) and [Labels](../lean/OddDiameter/Labels.lean) bound their number. [Five](../lean/OddDiameter/Five.lean) proves `short_gap` and `diameter_five`. |
| Theorem 8 and Corollary 9 | [Ball](../lean/OddDiameter/Ball.lean) and [Marked](../lean/OddDiameter/Marked.lean) bound the layers. [Packing](../lean/OddDiameter/Packing.lean) indexes runs by the last vertex of outdegree one. [Cover](../lean/OddDiameter/Cover.lean) proves `stability`, `no_run_gap`, `large_no_run` and `eventual`. The targets use the page 1 budget ranges. |
| Theorem 1 and Corollary 9 | [Sharp](../lean/OddDiameter/Sharp.lean) states the arc bound `optimum` under the run, diameter-five or order hypotheses. Its `optimal_runs` controls the maximum run at large order. |

The manuscript gives the short-run argument for general orders, uniqueness of the exceptional minimizer, inverse formula, comparison with the conjectures and asymptotic consequences of the packing estimate.

## Independent finite checks

[Verification](../checks/verify.py) computes distances by Boolean reachability. It scans graphs with $3\le m\le7$ and $m\le p\le m+3$ after ordering vertices by nonincreasing outdegree and requiring positive indegrees. This relabeling retains every strongly connected class in that range. The program tests the minimum formulas, the extra branch term at diameter five and the tree charges for relevant budgets.

The construction checks cover $2\le n\le20$ and $n\le m\le4n$ under both conventions. For $2\le k\le9$, the triangle calculation considers every allocation of $4k$ private vertices to the directed arcs with at most $k$ on any arc. A longer private run is excluded by equation (2) for the tested order and size. The only allocations within budget are uniform.
