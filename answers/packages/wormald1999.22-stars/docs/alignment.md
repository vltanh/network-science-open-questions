# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/StarPaths/Challenge.lean) · [Solution](../lean/palomar/StarPaths/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [definitions](../lean/StarPaths/Defs.lean) describe cycle weights, event masses and mutual contiguity for finite probability arrays.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `depletion` | Bound the drift expression for the scaled isolate fraction. |
| Lemma 2 | `changeWeight` | Cancel the factors converting path counts to vertex counts. |
| Lemma 3 | `available` | Represent each attainable order using 3, 5 and 7. |
| Lemma 4 | `hitWeight` | Bound the expected weighted hit from below given bounds on the hit masses and counts. |
| Lemma 5 | `iteration` | Accumulate multiplicative and additive losses in the recurrence for weighted hits. |
| Lemma 6 | `closure` | Evaluate the binomial convolution for each cycle order. |
| Lemma 7 | `pointComparison` | Bound the mass of an arbitrary event using pointwise overlap. |
| Theorem 8 | `transfer` | Prove mutual contiguity when both probability arrays admit arbitrarily large submasses with bounded density against the other. |

Theorem 8 is an abstract comparison on a sequence of finite spaces. The manuscript uses labelled graph spaces and likelihood truncations to obtain the hypotheses. The random graph construction, differential equations, Poisson limits, cycle enumeration, sampling and renewal estimates, limiting likelihood and verification of the overlap hypotheses for those spaces are manuscript proofs. The formal statements do not assert contiguity of the specific graph laws.

The [finite checks](../checks/paths.py) compare rational probabilities for repeated and distinct path orders, including preformed cycles and a population with no remaining paths. The path equations are tested by numerical integration.
