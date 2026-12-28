# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/HeadSwitch) · [Challenge](../lean/palomar/HeadSwitch/Challenge.lean) · [Solution](../lean/palomar/HeadSwitch/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Interpretation

The [projection estimates](../lean/HeadSwitch/Projection.lean) bound the sum of energies removed by fixing a single column in each row pair. The [cell inequalities](../lean/HeadSwitch/Pairs.lean) enter the three-row argument for small overlaps and the restriction to typical pairs. The [likelihood inequalities](../lean/HeadSwitch/Main.lean) compare a rejected transposition proposal with a reference shuffle. The update formula permits zero entries and uses the two displayed transport identities, with no division by vanishing masses.

The [matrix identities](../lean/HeadSwitch/Matrix.lean) compute the switching drift with diagonal cells available, given constant row and column sums. The manuscript bounds the cost of suppressing the proposals that create loops. The rank update is applied to the Gram matrix of the centered adjacency matrix. The [fluctuation estimates](../lean/HeadSwitch/Discount.lean) use orthogonality to the preceding discounted sum and a bound on the second moment of each innovation.

## Correspondence

The [audit](../lean/scripts/Audit.lean) checks the library and Solution. Comparator declarations are in the HeadSwitchChallenge namespace.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `simplex` | Bound the sum of squared correlations for an equicorrelated family. |
| Lemma 2 | `equalitySum` | Evaluate the linear component of centered assignment agreements. |
| Lemma 3 | `freeze` | Bound the change in a quadratic form after a coordinate is restored. |
| Lemma 4 | `colors` | Estimate the variance of a three-color contrast. |
| Lemma 5 | `increments` | Combine projected martingale increments with small residual errors. |
| Lemma 6 | `restrictCell` | Control the energy restricted to an exceptional event. |
| Lemma 7 | `absorb` | Absorb a small fraction of the full cell energy. |
| Lemma 8 | `assemble` | Combine the terms of the squared-generator inequality. |
| Lemma 9 | `rejection` | Bound the one-step likelihood second moment by the rejection scale. |
| Lemma 10 | `likelihood` | Propagate second moments through a change of transition probabilities. |
| Lemma 11 | `thinning` | Control the variance of a thinned population of initial marks. |
| Lemma 12 | `drift` | Sum the switch flow with diagonal cells allowed. |
| Lemma 13 | `center` | Express the switch drift in centered coordinates. |
| Lemma 14 | `quartic` | Expand the Frobenius square after a symmetric rank update. |
| Lemma 15 | `lower` | Bound a trajectory below by a discounted initial value and innovations. |
| Lemma 16 | `fluctuation` | Control a discounted sum by one-step innovation second moments. |

## Verification boundary

The operator estimates for the graph fibers, cell laws and counting, likelihood construction, shuffle spectrum, stationary matrix estimate, probabilistic applications and conclusions on relaxation and total variation are manuscript arguments. At fixed accuracy the upper bound has a factor $s^2$ over the lower bound for $s=\min(d,n-1-d)$. The second-moment cost of rejected proposals is a possible target for improvement.

The [exact checks](../checks/rates.py) enumerate loopless regular graphs at orders four and five on the lower-degree side. They test switch connectivity, the complement bijection, stub rejections, drift and the forbidden-loop correction. Rational Schur complements test the line projection bound for nearly balanced subsets with at most seven labels and the three-row conditional inequality with at most five nonconstant columns.
