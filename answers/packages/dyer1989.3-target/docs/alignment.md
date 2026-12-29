# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/Triples/Challenge.lean) · [Solution](../lean/palomar/Triples/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `Triples`. Each solution is its same-block relation on the index type. A row contains its index and distinct companions and has the required sum. Row equality inside each block gives an unordered partition. The types of `Item` indices are the original set and disjoint copies of the coordinate set for $A,C,E$. Values and charges are integers.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `zeroRows` | Nonnegative row charges and zero total force every row charge to vanish. |
| Lemma 2 | `localCharge` | Every triple of target sum has nonnegative charge. |
| Lemma 3 | `aligned` | Injectivity and zero charge prescribe the other indices in the block of a first item. |
| Lemma 4 | `restriction` | Restriction gives an input solution and no original row contains a padding item. |
| Lemma 5 | `extension` | The prescribed extension gives a solution for arbitrary coordinates. |
| Theorem 6 | `bijection` | Extension is bijective on the solution sets for injective coordinates. |
| Lemma 7 | `total` | The cardinality and value sum have the prescribed relation with the target. |
| Lemma 8 | `linear` | The coordinates on $\mathrm{Fin}(p)$ are injective, and distinct inputs give distinct outputs in the strict interval. |
| Theorem 9 | `repetition` | Constant zero coordinates give the strict interval and preserve feasibility for every padding size. |

The source reductions, complexity consequences, lower bound from the mean, extension multiplicity with repetitions and alternative minimum-coordinate proof are manuscript arguments. The [enumeration](../checks/padding.py) is independent of Lean.
