# Statements and scope

The [paper](paper.pdf) studies the coefficient of maximum matching size and the Legendre transform of the limiting pressure. The [Challenge](../lean/palomar/DimerLimit/Challenge.lean) gives the matching model and the statements compared with the [Solution](../lean/palomar/DimerLimit/Solution.lean). The [library](../lean/DimerLimit) works with finite sets of edges, each edge a set of distinct endpoints of cardinality two. An isolated vertex counts in the normalization. The input to `grand` is a log weight, while the input to `prob` is an activity. The matching density counts dimers per vertex.

## Endpoint and local convergence

| Paper | Lean declaration in `DimerLimitChallenge` | Meaning |
| --- | --- | --- |
| Theorem 1 and Section 7.3 | `cyclic` | Finite groups separating the displacements of a fixed periodic pattern have pressure and maximum-density limits, the limiting top coefficient gives the endpoint, and all feasible sizes with a limiting density give the Legendre transform. |
| Theorem 2 and Section 7.1 | `thermodynamic_limit`, `attained_limit`, `all_sizes` | Under the uniform bounds and pointwise pressure convergence the maximum-density result includes fixed attained density. The prescribed-size theorem requires graph orders tending to infinity. |
| Section 7.2 | `local_pressure`, `local_limit` | Local agreement of marked self-avoiding walk trees up to couplings of arbitrarily small missing mass gives pressure convergence and, with the orbit condition, the top coefficient theorem. |
| Proposition 9 | `saturate`, `log_concavity` | A finite dyadic estimate at maximum size, uniform over the graph order, and inequalities for the weighted coefficients. The proof of `all_sizes` uses the bounded-tilt estimate in [Restrict](../lean/DimerLimit/Restrict.lean), with the edge count per site bounded by a degree bound. |

The group in `cyclic` is written additively. The displacement list includes reversals. The hypothesis `Periodic` specifies the actual edge relation and every log weight on the finite group. A homomorphism may have proper image. The condition `Separating` means eventual injectivity on each finite set. For a lattice take the cell types in a unit cube, the ambient group of integral translations and the natural quotient maps. The kernel of a map has no nonzero vector of length below the shortest period. Coincidences among a finite list of distinct displacements are therefore absent on a tail. The theorem applies to that tail.

The equality of the pressure and density with those of van Hove sections uses the geometric argument in Section 7.3. The continuity argument for real-valued marks, approximating invariant weights, the explicit exponential and surface rates, the ratio and small-root consequences, the arithmetic of periods, and the switch construction use the paper.

## Finite matching estimates

| Paper | Lean declaration | Meaning |
| --- | --- | --- |
| Lemma 3 | `triangle_step`, `joint_triangle` | The product-measure exchange bound with and without a retained vacancy factor. |
| Theorem 4 | `Gap.pair_bound` | The explicit lower bound on joint vacancies and the bound on incident activity sums, independent of degree and order. |
| Lemma 5 | `dyadic_activities` | The logarithmic bound linear in the number of activity levels. |
| Proposition 6 | `realize`, `boundary` | Realization with invariant bounded log weights for strict means and uniform cost approximation for all feasible invariant means. The exported boundary statement only requires the approximating weights to be bounded. |
| Lemmas 7 and 8 | `matching_rows`, `move_profile` | Invariant tests give degree and odd set bounds. An invariant mean can be moved to the size of any profile passing the price tests. The uniform constant depends on the label type. Its explicit numerical bound uses the paper. |
| Section 12.2 | `Gap.even_coeff` | An injection bounds the even weighted moments for sets of vacant vertices by powers of the pair sum. |
| Theorem 18 | `Gap.orbit_bound` | The symmetry estimate for joint vacancies in terms of the number of vertex orbits. |
| Theorem 13 | `Ladder.ladder`, `Ladder.balanced_ladder` | The finite triangular ladders, maximum degree bound, edge activities, vacancy and odd set slack. The balanced construction includes a lower bound on every edge marginal. |

The predicate `Edmonds` states the inequalities. Membership of boundary points in the closed convex hull follows in the paper by taking limits of the realized means. The Lean proof of the endpoint needs the inequalities and the approximating costs. The general sharp upper bound from entropy in Theorem 17, the uniform marginal construction, mixing and entropy consequences and the transitive examples are manuscript results. Theorem 4 gives a weaker bound with a direct Lean proof.

## Finite tests

[verify.py](../checks/verify.py) compares vacancy and coefficient inequalities with a matching polynomial recurrence. It counts the perfect matchings before and after a degree-preserving switch and tests the period formula against enumeration on cyclic and skew quotients. These checks include the matching rules returned by [periods.py](../checks/periods.py). [ladder.py](../checks/ladder.py) evaluates the triangular ladder inequalities, transfer recurrence and basis exchanges. [activities.py](../checks/activities.py) tests variable activity ladders, variation estimates and the Hamming block coefficients using exact arithmetic.

The statement placeholders in Challenge serve as comparison targets. The callable proof terms are in Solution and its imports. [Audit](../lean/scripts/Audit.lean) checks the allowed axioms. [Replay](../checks/replay.py) exports both modules for Comparator. These checks concern the specified Lean statements and do not certify the additional estimates or the interpretation of a physical boundary convention.
