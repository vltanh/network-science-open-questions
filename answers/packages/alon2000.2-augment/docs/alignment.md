# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/DiameterThree/Challenge.lean) · [Solution](../lean/palomar/DiameterThree/Solution.lean) · [Proof dependencies](paper_routes.tsv)

In namespace `DiameterThree`, `Bounded` applies to the original graph. The relation `Step` permits equality or adjacency. Thus `Three` says every pair admits a walk of length at most three, allowing a shorter walk to be padded by equality. The witness includes an order equality, a degree bound, disjointness of the edge sets, the augmentation budget and the distance bound. The upper bound holds even for overlapping edge sets.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `select` | A representative for every isolate or vertex adjacent to a leaf. |
| Lemma 2 | `weighted` | Edge count and weighted sum over directed incidences. |
| Lemma 3 | `coverage` | Neighbourhood bounds and the cover of ordered pairs by rectangles. |
| Theorem 4 | `upper` | Universal cubic bound on the saving. |
| Lemma 5 | `smallSet` | Existence of a small dominating set by taking a closed ball. |
| Lemma 6 | `lift` | Extension by a star for arbitrary additional order. |
| Theorem 7 | `cube` | Finite graph construction for all positive alphabet sizes. |
| Theorem 8 | `refutation` | Failure of every quadratic bound beyond every degree threshold at arbitrarily large orders. |
| Theorem 9 | `transfer` | Savings at larger orders from any given diameter-three graph. |

Integer constants suffice by rounding up. The product graph has actual degree $3(q-1)$ and the Lean statement uses the upper bound $3q$. The derivation of the limiting coefficient from [Cames van Batenburg and Korsky](https://arxiv.org/abs/2608.03965v1), the exact degree observation and the connected starting graph variant are manuscript arguments.
