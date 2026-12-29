# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/StarGap/Challenge.lean) · [Solution](../lean/palomar/StarGap/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [definitions](../lean/StarGap/Defs.lean) specify atom weights, star cylinder masses, the inclusion and exclusion formula for meeting both groups, and weighted mixtures of normalized indicators.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `atoms` | Give a positive lower bound on each star configuration weight. |
| Lemma 2 | `cylinder` | Sum the binomial weights over the unspecified ports. |
| Lemma 3 | `ports` | Compute the correction for a star with two nonempty color classes. |
| Lemma 4 | `localBound` | Bound the connection increment at a fixed active exterior. |
| Lemma 5 | `comparison` | Compare the weighted sums of connection probabilities given a sufficiently heavy fully colored exterior. |
| Lemma 6 | `cylinders` | Bound the product of opening probabilities for sets using at most four ports per star and give equality below four. |
| Lemma 7 | `overlap` | Bound a normalized joint probability from the incidence count inequality. |
| Lemma 8 | `mixture` | Expand the weighted first and second moments. |
| Theorem 9 | `threshold` | Transfer the mixture bound along a nonincreasing sequence of event masses. |

In Lemma 3 the Lean target begins with the inclusion and exclusion expression. In Lemma 5 the exterior configurations are a finite set with weights and color counts. Theorem 9 assumes the comparison sequence and the joint moment bounds. It derives the reciprocal estimate for the initial event mass by a quadratic inequality.

The graph arguments in the manuscript justify the hypotheses. They include the use of independent stars, the detour construction giving a fully colored exterior, the choice of constants, the terminal comparison and the identification of port counts with path incidences. The proof of the main result and its passage to infinite paths depend on those arguments. The [finite checks](../checks/stars.py) test the construction.
