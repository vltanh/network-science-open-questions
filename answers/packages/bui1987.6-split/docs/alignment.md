# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/SplitTree/Challenge.lean) · [Solution](../lean/palomar/SplitTree/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `SplitTree` and the comparison namespace is `SplitTreeChallenge`. Integer division of $(d+1)$ by two represents the ceiling of $d/2$. The predicate `incidence` encodes which terminals the expensive arcs force. The function `hd` sums the absolute differences of bits on a finite set. The parity sign is $(-1)^m$.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `hyperMargin` | The mark, density and whole-net estimates give a hypergraph margin. |
| Lemma 2 | `graphMargin` | The mark and density estimates give a graph margin. |
| Lemma 3 | `gadget` | The cheapest allowed auxiliary bits charge one for a split net. |
| Lemma 4 | `rounding` | Thresholding incurs at most twice the scalar error. |
| Lemma 5 | `row` | Thresholding a vector gives a bound on its number of bit errors. |
| Lemma 6 | `triangle` | Bit distance obeys the triangle inequality. |
| Theorem 7 | `refine` | A positive cut margin dominates the disagreement penalty at small distances. |
| Theorem 8 | `exclude` | A distant competitor loses under the small-cut and seed bounds. |
| Lemma 9 | `evenFilter` | The sign sum detects simultaneous even incidence counts. |
| Lemma 10 | `squareCost` | The total deficit controls the loss in the sum of squares. |
| Lemma 11 | `sibling` | Separated means with bounded errors order leaf pair counts. |
| Lemma 12 | `block` | Pair count bounds imply a strict whole-leaf margin. |
| Lemma 13 | `liftMargin` | A rounding gain above the mark loss transfers a weak margin to a strict one. |

Theorems 7 and 8 compare objective values under explicit hypotheses. Lemmas 12 and 13 assume the counting inequalities used in the final step. Their applications to actual graphs, the network and walk algorithms, enumeration, probability estimates, uniqueness and recovery are arguments in the manuscript.
