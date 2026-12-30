# The statements in OrderTies

[Manuscript](paper.pdf) · [Declarations](../lean/palomar/OrderTies/Challenge.lean) · [Proofs](../lean/palomar/OrderTies/Solution.lean) · [Comparator](../lean/palomar/OrderTies/comparator.json)

The Lean results cover the numbered statements. The limit theorem takes a family of finite experiments as a hypothesis. Sections 2 to 5 construct the experiments for regular graphs in the manuscript.

| Manuscript | Declaration in `OrderTies` | Content |
| --- | --- | --- |
| Lemma 1 | `orderEntropy` | The size-biased mean log weight bounds the log mean weight from above. |
| Lemma 2 | `pinBound` | Permutations comparing fibers bound a single assignment mass. |
| Lemma 3 | `markSum` | Bounds for assigned times sum to a product of tail bounds. |
| Lemma 4 | `wordTransport` | Incidence and rank correspondences preserve allowed words, tags and weights, with the inverse acting letter by letter. |
| Lemma 5 | `dyadicLoss` | Following increasing indices bounds the loss from a forest or a cycle cut at its minimum. |
| Lemma 6 | `switchGap` | A weight-preserving partial bijection reduces the lower comparison to the unmatched masses. |
| Lemma 7 | `completeCoupling` | The normalized product of the residual margins completes the partial coupling. |
| Lemma 8 | `orderedSums` | The first different increment dominates the tail and the test width. |
| Lemma 9 | `boxBound` | Successful paths give disjoint interval events, so their weighted mass is at most the largest coefficient. |
| Lemma 10 | `pairBound` | A pointwise density bound transfers an interval estimate to a pair of draws. |
| Lemma 11 | `windowCap` | A common experiment bounds every interval mass. |
| Theorem 12 | `pairLimit` | For eventually dominated laws, representations with arbitrarily small errors imply a vanishing pair probability. |

## Interpretation

The [definitions](../lean/OrderTies/Defs.lean) use positive integer ranks and times in the graph application. A letter records its time, the vertices at its outer incidences, the outer sites and an optional middle site. Its incidence list includes the middle at both ends. An allowed triple has middle rank strictly above time, which implies it differs from both outer sites. The two orientations have half weight each. Concatenating the words in time order retains their times. The transport keeps this order. A tag identifies a whole cut, a layer or the complement. The word theorem works for general incidence systems with the stated correspondence.

The dyadic estimate uses nonnegative integer charges. In a forest take the topological order and base zero. In a cycle start after a minimum and take that minimum as the base. The passage from this deterministic bound to the expected rank kernel uses a summation in Section 3.

The condition `represented` quantifies over finite index sets, outcome laws, increments and draws. It requires the event inequality (8) for all sets. With a fixed count box the experiment has finitely many outcomes, which may be enumerated in any order. Its prefix tree supplies the data in Section 4. The Lean index in `pairLimit` can enumerate the admissible sizes in increasing order. The statistic is the ratio to uniform, and the interval of width twice the radius around the first draw contains the second exactly when their ratios differ by at most that radius.

## Limits of verification

The counting of forbidden point pairs and the positive expansion, the incidence correspondence for the particular graphs, the exceptional-mass estimates and the construction of the marked switching graph are manuscript arguments. The proof of the small-cycle limit is external. The specialization to regular graphs and the construction establishing `represented` are outside the Lean theorem. The finite Python checks test instances and do not imply a limit.
