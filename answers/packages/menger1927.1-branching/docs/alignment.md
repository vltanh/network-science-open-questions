# Formal statements and scope

[Manuscript](paper.pdf) · [Definitions](../lean/BranchOrder/Defs.lean) · [Challenge](../lean/palomar/BranchOrder/Challenge.lean) · [Solution](../lean/palomar/BranchOrder/Solution.lean)

## Branching order

[Menger, p. 105](https://doi.org/10.4064/fm-10-1-96-115) counts the components of the boundaries of arbitrarily small neighborhoods. His curve theorem on p. 98 uses the number of boundary points. The [formalization of that theorem](https://github.com/formal-network-science/lean4-menger1927/blob/6011f16f8a4aa09a5501200a9a881ec68731ddd4/Menger1927/PartI/Theorem.lean#L331) has a regular curve hypothesis.

In Lean, `Few S m` is the existence of an injection from the connected components of the subspace $S$ to `Fin m`. All frontiers are relative to the given space. In `AtMost p m` every neighborhood $O$ of $p$ contains a neighborhood $U$ of $p$ with `Few (frontier U) m`. The witness need not be open. The predicate `At p m` adds that every bound is at least $m$. Condition (F) allows the bound to depend on both $p$ and $O$. Theorems 5 to 7 require second countability.

`OpenWitness` uses connected open witnesses. `SmallRims` is property (R), which in addition requires the frontier to be nonempty and connected. The predicate `Profile p m` gives exact branching order $m$ at $p$ and exact order one at every other point, with open witnesses in both cases. Theorems 13 and 15 and Corollary 14 use $m=n+1$ with $n$ a natural number. The resulting metric spaces are second countable, equivalently separable.

## Fans and subcontinua

`HasFan p j` quantifies over functions from `Fin j` to continuous injective parametrizations on the real unit interval. All start at $p$. Equality of values on distinct arms forces their common value to be $p$. For $j=0$ the family is empty. In the Hausdorff spaces here each arm is a homeomorphism onto its image.

`Preserves p z f r` is (P). The continuous map $f$ sends $z$ to $p$ and has a continuous left inverse $r$. The projection $r$ is injective on each compact preconnected subset, and each such subset containing $p$ lies in the range of $f$. The empty set satisfies both tests. The converse correspondence follows by taking continuous images of compact connected sets under $f$ and $r$. The theorem about fans needs only continuous injections and the containment condition.

## Comparison targets

The comparison declarations are in `BranchOrderChallenge`. The [proof references](paper_routes.tsv) give their manuscript dependencies.

| Manuscript | Declaration | Statement |
| --- | --- | --- |
| Lemma 1 | `components` | Bound the number of connected components exactly by a cover with preconnected pieces, allowing empty pieces. |
| Lemma 2 | `point_bound` | Every local bound on frontier points dominates the branching order. |
| Theorem 3 | `finite_rims` | A connected regular Hausdorff space satisfying (F) is locally connected. |
| Theorem 4 | `component_rims` | Every component of a regular Hausdorff space satisfying (F) is locally connected. |
| Theorem 5 | `extension` | An open subset of an intersection of clopen sets extends inside any prescribed open superset with exactly the same frontier. |
| Theorem 6 | `quasi` | Every component equals its quasicomponent under the hypotheses of Theorem 5. |
| Theorem 7 | `transfer` | The ambient branching order bounds the ordinary order in the component from below. |
| Lemma 8 | `plane` | A planar Bernstein set exists. |
| Lemma 9 | `traces` | Every planar Bernstein set is nontrivial, connected and locally connected, and its compact subsets are countable. |
| Theorem 10 | `product_rims` | The product of two nontrivial connected locally connected T1 spaces has property (R). |
| Theorem 11 | `bouquet_profile` | The distinguished point has order equal to the number of spokes. Every other point has order one. |
| Theorem 12 | `fan_equiv` | A retraction satisfying (P) preserves existence of every finite fan at the distinguished point. |
| Theorem 13 | `realize` | Prescribe a pointed space of compact connected subsets and any positive branching order. |
| Corollary 14 | `counterexample` | Prescribe any positive order with no nondegenerate compact connected subset and no arc anywhere. |
| Theorem 15 | `independent` | Prescribe a positive branching order and any nonnegative finite maximum number of arms independently. |

## Evidence and limits

The [selection argument](../lean/BranchOrder/Selection.lean) uses Mathlib’s [perfect set theorem](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/MetricSpace/Perfect.lean#L136). The [Bernstein argument](../lean/BranchOrder/Traces.lean) uses [connectedness of countable complements](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Normed/Module/Connected.lean#L116). Compact connected projections use [total disconnectedness of countable metric subspaces](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Separation/CompletelyRegular.lean#L319). The [star argument](../lean/BranchOrder/Independence.lean) uses [local connectedness of quotients](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Connected/LocallyConnected.lean#L154).

The positive consequence for locally compact separable metric spaces uses [Bankston, Theorem 2.2](https://www.mscsnet.mu.edu/~paul/Paper/08bankston.pdf#page=4). Theorem 4 supplies local connectedness of the component. Theorem 7 compares branching order with ordinary order there by testing every finite bound on the number of relative frontier points of small open sets. The classical step from ordinary order to arcs is outside the Lean statements. It gives existence of a fan, with larger fans possible. The separate question about saturation has no formal target here.

The [audit](../lean/scripts/Audit.lean) covers the library and the Solution. The [comparator](../lean/palomar/BranchOrder/comparator.json) permits `propext`, `Classical.choice` and `Quot.sound`. Proof placeholders are confined to the Challenge. The [replay](../checks/replay.py) compares exports from a trusted build using Lean, Nanoda and verified Con-Ron. The [finite checks](../checks/verify.py) exercise the clopen minimum, priority assignment, product formula, bouquet lower bound and finite path stars. The Bernstein construction uses classical choice and has no finite enumeration.

A literature search on 27 December 2026 covered citations of Menger’s work, the arc theorem, finite cut spaces, planar Bernstein sets, arXiv, GitHub, Palomar subject listings and Zenodo records indexed by DataCite. It did not identify a result prescribing branching order and maximum fan size independently. The manuscript makes no priority claim.
