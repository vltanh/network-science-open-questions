# Manuscript and Lean

[Shared definitions](../lean/SelectBudget/Defs.lean) use `GoalKind.path` for either Hamiltonian algorithm and `GoalKind.matching` for the matching algorithm. At positive deficit $j$, `rate m (j-1)` is the number of fresh targets. In the backward survival recurrence, `p (h-1) (j-1)` means the probability of reducing deficit $j$ by one with $h$ calls left. Zero is absorbing. The probabilities may depend on the horizon and the state.

| Manuscript | Declaration in `SelectBudget` | Scope |
| --- | --- | --- |
| Lemma 1 | `transfer` | Weighted injection with an exponential bound from the sum of reciprocal denominators. |
| Lemma 2 | `favorite` | Inclusion of a maximal-weight vertex under the fixed-size residual star law. |
| Lemma 3 | `weights` | Exact drift identity and bounds on the path and matching weights. |
| Theorem 4 | `upper` | Finite survival upper bound from a lower bound on the drop probabilities. |
| Theorem 5 | `lower` | Finite survival lower bound from upper bounds through any smaller initial state. |
| Lemma 6 | `meanProduct` | Expected product of uniform draws without replacement bounded by the power of the mean. |
| Lemma 7 | `noMarks` | Exponential avoidance bound from the sum of marked fractions. |

[Challenge](../lean/palomar/SelectBudget/Challenge.lean) and [Solution](../lean/palomar/SelectBudget/Solution.lean) share the definitions and theorem statements. The comparison uses the [manifest of declarations](../lean/palomar/SelectBudget/comparator.json). [Source citations](paper_labels.tsv) and [audited proof dependencies](paper_routes.tsv) connect the numbered proof steps.

The main asymptotic theorem is a manuscript result. The graph histories, their likelihood factorization, concentration, comparison of graph trajectories to the deficit recurrence, closure via hidden terminal edges, density obstructions, limiting laws and experiment are outside the formalization. The star lemma concerns a finite weighted sample, and the survival theorems accept drop probabilities satisfying explicit inequalities.
