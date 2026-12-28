# Formal scope

The [manuscript](paper.pdf) computes principal coefficients in the selective trace expansion. The [Challenge](../lean/palomar/SelectiveCoefficients/Challenge.lean) specifies the formal statements. The [proof routes](paper_routes.tsv) give their dependencies.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `geometricBinomial` | Bound a binomial factor by a geometric one. |
| Theorem 2 | `certificate` | Give a truncation certificate at one from an absolute majorant. |
| Lemma 3 | `averageZero` | Detect the zero polynomial by a positive average over lengths. |
| Theorem 4 | `cancellation` | Extract the polynomials of a smoothed expansion from negligible remainders. |
| Lemma 5 | `localIncidences` | Charge single-use incidences to degree. |
| Theorem 6 | `singles` | Bound the single-use chain count by twice the exterior rank. |
| Theorem 7 | `poleOrder` | Bound pole order and specialize to the first possible loss. |
| Lemma 8 | `attachments` | Sum the normalized tail and bridge weights. |
| Theorem 9 | `portProduct` | Combine the direct and bridge factors into a product. |
| Theorem 10 | `loss` | Evaluate the weighted sum and detect strict loss. |

## Interpretation

The Taylor certificate uses a real sequence with an absolutely convergent majorant at radius $b(1+\eta)$. It bounds the truncation error in a fixed coefficient of the expansion about one. The cancellation theorem takes real polynomials averaged at lengths from $k$ to $2k$ with arbitrary nonnegative weights summing to one. It assumes the limits for the remainder and individual damped terms.

The incidence theorem takes degrees and single-use counts satisfying the local parity implication, the degree sum and a bound on the number of exceptional vertices. The pole theorem takes the resulting bound together with the order and derivative inequalities. The loss identities use real counts and sums over an arbitrary finite index set. Positivity of at least one term is a hypothesis.

## Manuscript scope

The application to random regular graphs, the walk enumeration, finite automata, analytic estimates, use of Friedman's square-root remainder, complexity bounds and explicit degree-ten example are manuscript proofs. Lean does not derive the coefficient formula from the graph model. [Exact checks](../checks/coefficients.py) compare small permutation averages and independently enumerate the example's rooted walks with coverage and at least one single traversal of a cycle edge.
