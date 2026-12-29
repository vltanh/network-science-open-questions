# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Renewal/Challenge.lean) · [Solution](../lean/palomar/Renewal/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [definitions](../lean/Renewal/Defs.lean) specify monochromatic subsets and the stretched exponential exponent. Each listed result is proved independently.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `density` | Extract an event of positive mass from a lower bound on a weighted mean. |
| Lemma 2 | `averaged` | Bound the product tail using a factorization of moments on a finite weighted space. |
| Lemma 3 | `walls` | Bound the total grouped length by the sum of terminal wall widths with an additive remainder. |
| Lemma 4 | `crossing` | Multiply crossing bounds at a given total width. |
| Lemma 5 | `mesh` | Extract a monochromatic subset of passing cells and sum its possible weights. |
| Lemma 6 | `moments` | Prove summability with polynomial weights under a positive stretched exponent. |
| Lemma 7 | `slower` | Compare a tail of subunit stretched exponent to arbitrary exponentials. |

Lemma 2 permits arbitrary nonnegative weights satisfying the factorization. Lemma 5 takes the joint monochromatic bounds as hypotheses. In Lemma 6 the series starts at zero, which has no effect on summability. Summability for real terms over the natural numbers implies absolute convergence.

The main result is proved in the manuscript. The stationary law, favorable rectangles, independence and geometry of the crossing tests, almost sure estimates, scale optimization and evaluation of the thresholds lie outside the Lean statements. The [finite tests](../checks/renewal.py) illustrate the construction and estimates.
