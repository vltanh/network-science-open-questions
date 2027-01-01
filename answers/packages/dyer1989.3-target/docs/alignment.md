# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/Triples/Challenge.lean) · [Solution](../lean/palomar/Triples/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [definitions](../lean/Triples/Defs.lean) use integer-valued entries on a finite index type. A row of the same-block relation contains its index and distinct companions of the required sum. Row equality inside each block gives an unordered partition. `Parts` is the type of such relations. Equal values at distinct indices remain distinct items.

## Target and solution sets

`ValidList` specifies length $3m$, injectivity, the strict interval and total $mT$. The packing statements take $m>0$. The middle and padding lemmas also allow the empty list. The integer margin $D$ in the manuscript differs from the type parameter in `Item I D`, the disjoint union of the original indices and the auxiliary classes.

`Source` requires distinct positive entries across the matching classes, each below $t$, with total $rt$. The source pairing set is `Pairings a b d` with $d_i=t-c_i$. Each third-class entry specifies a block by a pair of permutations giving its partners. There is no factor for ordering the blocks.

The functions `bands` and `padding` give the solvable middle and the uniquely partitioned middle, respectively. Write $P=T+3(T\bmod 4)$ and put $D=8t$, $p=m-r>0$. The hypotheses of `sharp` and `direct` are $P\ge18p+6+12D$ and $P\ge24p+12D$. The former constructs both the primary and the normalization inputs, while the latter gives a direct equivalence with the matching solutions. In the charge construction Lean uses the scale parameter `T` at manuscript scale $W$ and target $3W$.

The order for an exact ratio $u/v$ is $96vt$. For a prescribed target `trial` doubles from $r+1$ and `firstTrial` selects the first successful exponent by decidable search. The proof bounds this exponent by the base-two logarithm of the output order. The order is polynomially bounded in $t$, regardless of monotonicity of the target.

## Compared statements

The [comparator](../lean/palomar/Triples/comparator.json) compares declarations in `TriplesChallenge`. Each solution applies the corresponding result in `Triples`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `meanBound` | The mean is at least that of the lightest list above the strict lower bound. |
| Corollary 2 | `subcriticalOrder` | A valid list at a ratio c below 18 has order at most 3/(18-c). |
| Lemma 3 | `filler` | The odd interval centered at an integer admits an equal-sum partition. |
| Proposition 4 | `endpoint` | A valid list at 18m has odd order, is the centered interval up to relabelling, and is solvable. Conversely the odd centered list is valid. |
| Lemma 5 | `middle` | The partner permutation places a partition of distinct entries inside the prescribed margins. |
| Lemma 6 | `separation` | A high entry forces one partner of each low type satisfying the numerical matching equation. |
| Proposition 7 | `factor` | Partitions correspond to a pair of matching permutations together with an arbitrary partition of the middle list. |
| Lemma 8 | `normal` | The identity permutations are the sole solution of the normalization problem. |
| Lemma 9 | `sourceFallback` | Unary sources with no solution and with a unique solution handle infeasible and empty inputs. |
| Theorem 10 | `sharp` | The primary and normalization lists are valid. The normalization count is positive. The product equivalence gives the count quotient and the decision criterion. |
| Corollary 11 | `rationalOrder` | At a rational ratio above 18, the order 96vt realizes the ratio and the count quotient. Above 24 it also gives the solution bijection. |
| Proposition 12 | `attainable` | Existence of a valid list and existence of a valid solvable list are both equivalent to the integer packing criterion. |
| Corollary 13 | `minimumTarget` | The minimum is attained by a solvable list for each parity. |
| Proposition 14 | `prescribedOrder` | The doubling search terminates with a polynomial order bound, firstness and the finite reduction at each prescribed target. |
| Lemma 15 | `forced` | The consecutive pairs and their complements give a valid middle list with a unique partition. |
| Theorem 16 | `direct` | The reduction with a uniquely partitioned middle gives an equivalence of solution sets, equality of counts and equivalence of feasibility. |
| Lemma 17 | `zeroRows` | Nonnegative row charges and zero total force every row charge to vanish. |
| Lemma 18 | `localCharge` | Every triple of target sum has nonnegative charge. |
| Lemma 19 | `aligned` | Injectivity and zero charge prescribe the other indices in the block of a first item. |
| Lemma 20 | `restriction` | Restriction gives an input solution and no original row contains a padding item. |
| Lemma 21 | `extension` | The prescribed extension gives a solution for arbitrary coordinates. |
| Theorem 22 | `bijection` | Extension is bijective on the solution sets for injective coordinates. |
| Lemma 23 | `total` | The cardinality and value sum have the prescribed relation with the target. |
| Lemma 24 | `linear` | The centered coordinates are injective and give distinct values in the strict interval for distinct inputs in the indicated range. |
| Lemma 25 | `tags` | The matching tags give distinct entries with the prescribed total, bounds and solution set. |
| Corollary 26 | `parsimonious` | The construction from a matching instance at target 84m is valid and bijective with that target at most the square of the order. |
| Theorem 27 | `repetition` | Constant zero coordinates give the strict interval and preserve feasibility for every padding size. |
| Proposition 28 | `multiplicity` | Matching the auxiliary types gives the square of a factorial as the exact multiplier. |
| Theorem 29 | `repeatedSource` | For any positive integer exponent the translated matching instance with repetitions has the required length, total, strict bounds and exact count. |

## Limits of the formalization

The reductions start at a valid finite matching problem. The numerical source theorem, the preprocessing algorithm, bit complexity and complexity deductions are outside Lean. The [enumeration](../checks/padding.py) provides independent finite examples. The [audit](../lean/scripts/Audit.lean) checks the axioms and records the dependency relation for comparison with the manuscript.
