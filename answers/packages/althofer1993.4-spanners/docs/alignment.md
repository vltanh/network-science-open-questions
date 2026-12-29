# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ShortDetour/Challenge.lean) · [Solution](../lean/palomar/ShortDetour/Solution.lean) · [Dependencies](paper_routes.tsv)

The namespace is `ShortDetour`. The comparison targets use `ShortDetourChallenge`. A path is a list of edge indices. The input family `paths e` represents all detours excluding the edge. The predicate `works` requires every omitted edge to have a retained detour within the stretch budget.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `costs` | Length comparison on a path. |
| Theorem 2 | `necessity` | Mandatory edge certificate under distortion. |
| Theorem 3 | `construction` | Retained set gives the required local replacement property. |
| Lemma 4 | `excess` | Optional retained edges outside the cheap set have a long-edge witness. |
| Theorem 5 | `witness` | The witness can be required to meet a given length cap. |
| Lemma 6 | `clock` | Scalar exponential moment estimate. |
| Lemma 7 | `simplex` | Finite exponential sum bound for a marked edge. |
| Lemma 8 | `split` | Length deviation on a fixed window. |
| Theorem 9 | `truncation` | Weighted correction estimated from the signed count. |
| Lemma 10 | `variance` | Algebraic scaling of pair error bounds. |
| Lemma 11 | `cycles` | Injection into the family of witness cycles. |

The graph interpretation of detours, probabilistic path counts, exploration, joint distance limits, covariance, quantile coupling, concentration, cycle overlap estimates and asymptotic results are manuscript arguments. The formalization concerns deterministic certificates and finite inequalities.
