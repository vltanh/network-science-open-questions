# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/Triples/Challenge.lean) · [Solution](../lean/palomar/Triples/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [definitions](../lean/Triples/Defs.lean) use integer-valued entries on a finite index type. A row of the same-block relation contains its index and distinct companions of the required sum. Row equality inside each block gives an unordered partition. `Parts` is the type of such relations. Equal values at distinct indices remain distinct items.

## Target and solution sets

`ValidList` specifies length $3m$, injectivity, the strict interval and total $mT$. The packing statements take $m>0$. The middle and padding lemmas also allow the empty list. The integer margin $D$ in the manuscript differs from the type parameter in `Item I D`, the disjoint union of the original indices and the auxiliary classes.

`Source` requires distinct positive entries across the matching classes, each below $t$, with total $rt$. The source pairing set is `Pairings a b d` with $d_i=t-c_i$. Each third-class entry specifies a block by a pair of permutations giving its partners. There is no factor for ordering the blocks.

The functions `bands` and `padding` give the solvable middle and the uniquely partitioned middle, respectively. Write $P=T+3(T\bmod 4)$ and put $D=8t$, $p=m-r>0$. The hypotheses of `sharp` and `direct` are $P\ge18p+6+12D$ and $P\ge24p+12D$. The former constructs both the primary and the normalization inputs, while the latter gives a direct equivalence with the matching solutions. In the charge construction Lean uses the scale parameter `T` at manuscript scale $W$ and target $3W$.

## Compared statements

The [comparator](../lean/palomar/Triples/comparator.json) compares declarations in `TriplesChallenge`. Each solution applies the corresponding result in `Triples`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `meanBound` | The mean is at least that of the lightest list above the strict lower bound. |
| Lemma 2 | `filler` | The odd interval centered at an integer admits an equal-sum partition. |
| Proposition 3 | `endpoint` | A valid list at 18m has odd order, is the centered interval up to relabelling, and is solvable. Conversely the odd centered list is valid. |
| Lemma 4 | `middle` | The partner permutation places a partition of distinct entries inside the prescribed margins. |
| Lemma 5 | `separation` | A high entry forces one partner of each low type satisfying the numerical matching equation. |
| Proposition 6 | `factor` | Partitions correspond to a pair of matching permutations together with an arbitrary partition of the middle list. |
| Lemma 7 | `normal` | The identity permutations are the sole solution of the normalization problem. |
| Theorem 8 | `sharp` | The primary and normalization lists are valid. The normalization count is positive. The product equivalence gives the count quotient and the decision criterion. |
| Proposition 9 | `attainable` | Existence of a valid list and existence of a valid solvable list are both equivalent to the integer packing criterion. |
| Corollary 10 | `minimumTarget` | The minimum is attained by a solvable list for each parity. |
| Lemma 11 | `forced` | The consecutive pairs and their complements give a valid middle list with a unique partition. |
| Theorem 12 | `direct` | The reduction with a uniquely partitioned middle gives an equivalence of solution sets, equality of counts and equivalence of feasibility. |
| Lemma 13 | `zeroRows` | Nonnegative row charges and zero total force every row charge to vanish. |
| Lemma 14 | `localCharge` | Every triple of target sum has nonnegative charge. |
| Lemma 15 | `aligned` | Injectivity and zero charge prescribe the other indices in the block of a first item. |
| Lemma 16 | `restriction` | Restriction gives an input solution and no original row contains a padding item. |
| Lemma 17 | `extension` | The prescribed extension gives a solution for arbitrary coordinates. |
| Theorem 18 | `bijection` | Extension is bijective on the solution sets for injective coordinates. |
| Lemma 19 | `total` | The cardinality and value sum have the prescribed relation with the target. |
| Lemma 20 | `linear` | The centered coordinates are injective and give distinct values in the strict interval for distinct inputs in the indicated range. |
| Lemma 21 | `tags` | The matching tags give distinct entries with the prescribed total, bounds and solution set. |
| Corollary 22 | `parsimonious` | The construction from a matching instance at target 84m is valid and bijective with that target at most the square of the order. |
| Theorem 23 | `repetition` | Constant zero coordinates give the strict interval and preserve feasibility for every padding size. |
| Proposition 24 | `multiplicity` | Matching the auxiliary types gives the square of a factorial as the exact multiplier. |
| Theorem 25 | `repeatedSource` | For any positive integer exponent the translated matching instance with repetitions has the required length, total, strict bounds and exact count. |

## Limits of the formalization

The reductions start at a valid finite matching problem. The numerical source theorem, preprocessing of empty or infeasible inputs, choices of the order for asymptotic target functions, polynomial time and complexity deductions are outside Lean. The [enumeration](../checks/padding.py) provides independent finite examples. The [audit](../lean/scripts/Audit.lean) checks the axioms and records the dependency relation for comparison with the manuscript.
