# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/GibbsGrid/Challenge.lean) · [Solution](../lean/palomar/GibbsGrid/Solution.lean) · [Dependencies](paper_routes.tsv)

The namespace is `GibbsGrid`. The real probability measure in Lean represents the law of the gap. The baseline uses the positive part of the real input, so the estimates also apply to laws charging negative values. The indicator uses a strict upper endpoint for the sublevel and a closed lower endpoint for the complementary tail. The asymptotic test quantifies over every fixed fraction of the depth in the open unit interval.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `telescope` | Telescoping formula with truncation of the natural floor. |
| Lemma 2 | `bounds` | Pointwise comparison for a nonnegative threshold. |
| Lemma 3 | `average` | Integration of cumulative indicators against a probability law. |
| Lemma 4 | `comparison` | Integrated comparison of tail mass and grid sum. |
| Lemma 5 | `baseline` | Baseline bounds for the grid denominator. |
| Lemma 6 | `stopping` | Control of the endpoint using a positive reference volume. |
| Theorem 7 | `normalized` | Comparison after division by the baseline. |
| Theorem 8 | `measured` | Comparison with the reference volume guard. |
| Theorem 9 | `criterion` | Asymptotic equivalence for probability laws of the gap as the depth diverges. |
| Lemma 10 | `doubleCount` | Adjacent binomial multiplicities up to one third of the edge capacity. |
| Lemma 11 | `preserve` | Preservation of strict comparisons at a threshold. |
| Lemma 12 | `shift` | The relative weight of a level after moving it. |
| Lemma 13 | `amplification` | Lower estimate for a finite sum using a subset. |
| Lemma 14 | `growth` | Multiplicity bound for a prescribed index offset. |
| Lemma 15 | `volumeCode` | Equal ranks imply the same threshold comparisons. |
| Lemma 16 | `offsets` | Counting positions with a large offset inside classes. |
| Theorem 17 | `obstruction` | Indistinguishable gaps and a lower bound on the new band weight for an arbitrary finite threshold set. |

The interpretation of the input measure as the pushforward of a null law is in the manuscript. The fixed grid for nonpositive potentials, robustness under multiplicative error, general measure extension by infinite summation, graph examples and limiting adaptive query argument are manuscript results. The finite obstruction compares all thresholds in a given set. Its proof chooses the first representative in each cell, with monotonicity on an interval used in the manuscript.

The lower bound applies to unrestricted monotone functions of edge count. It leaves randomized query procedures and fixed low interaction orders open.
