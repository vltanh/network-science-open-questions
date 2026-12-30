# Manuscript and Lean

[Shared definitions](../lean/Pitch/Defs.lean) use the signed interval $[-b,a]$ on an oriented edge. Its support function `charge` applies to one real difference, `bill` sums over the edge set, and `delivery` sums net inflow. In priority comparisons `earlier` means strictly less in lexicographic order.

| Manuscript | Declaration in `Pitch` | Scope |
| --- | --- | --- |
| Lemma 1 | `weakDual` | Net inflow valued at vertex prices is bounded by the sum of charges on differences. |
| Lemma 2 | `mixCriterion` | Lexicographic equality at each member of a positive mixture when the comparison holds in both directions. |
| Lemma 3 | `lexSupport` | Componentwise domination of the mixture suffices for the same conclusion. |
| Lemma 4 | `blockPrice` | A weighted sum bound from the minimum and maximum rates and a coefficient covering the tail. |
| Lemma 5 | `optimalSpend` | Dominance of an expenditure rule with a threshold on marginal savings. |
| Theorem 6 | `rigidity` | A support-minimal minimizer excludes any nonzero supported direction defining a feasible line. |
| Theorem 7 | `supportedRank` | The supported subspace has dimension bounded by the number of linear tests whose common kernel gives feasible directions. |
| Lemma 8 | `chainCount` | The degree and cycle rank inequalities imply the chain count bound. |
| Lemma 9 | `readings` | Linear tests on the aggregate field sum the individual contributions. |
| Theorem 10 | `recover` | Recovery of a budget-feasible original-edge allocation from overlapping occurrences under monotone residual laws. |
| Lemma 11 | `scaled` | Relative approximation inequality from the size of the rounding step and the allowance bounds. |
| Lemma 12 | `subsetCriterion` | Endpoint criterion for attaining the budget as total saving in the tree example. |

The minimum condition `sparseOpt` quantifies over a family of fields and excludes an equally good field with properly contained support. The subspace in Theorem 7 may be any supported subspace with the stated perturbation property. The application takes the circulation space on the support. In Theorem 10 the spend cap is zero on a protected edge, and `collect` sums contributions over the occurrences of each edge.

The [Challenge](../lean/palomar/Pitch/Challenge.lean) and [Solution](../lean/palomar/Pitch/Solution.lean) use matching statements with the [comparator](../lean/palomar/Pitch/comparator.json). The [manuscript labels](paper_labels.tsv) and [proof dependencies](paper_routes.tsv) give the correspondence.

The main algorithmic theorem is a manuscript result. The residual path arguments for attaining the dual and tight prefixes, the attack polytope and radix reductions, the application of block pricing, the surface representation, the chain decomposition, dynamic programming, bit complexity, approximation scheme and hardness reduction are outside the Lean proofs. The finite examples test instances independently of the formal proofs.
