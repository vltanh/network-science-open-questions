# Formal statements and scope

The [Challenge](../lean/palomar/BirthWidth/Challenge.lean) and [Solution](../lean/palomar/BirthWidth/Solution.lean) use the namespace `BirthWidthChallenge`. The library is under [BirthWidth](../lean/BirthWidth). [Proof dependencies](paper_routes.tsv) use the labels in the [manuscript](paper.pdf).

The notation `rate` means $h$, and `quiet N` is $Q_N$ for decisions at levels $1$ through $N$. In the color calculation `block a j` is $c(a,j)$, `mass a d` is $M(a,d)$, and `lower d i` decreases the selected increment by one. The sum `step` uses a predecessor only at a positive increment.

The ordered finite type in `flow` can have ties in the excess after any choice of tie breaking. The entries at tied levels vanish. The predicate `rising` requires strict upper triangularity. The row convention is $w=v+wK$, and `sectionDet` uses $L_d(K)$ from the finite formula. In Theorem 6 each level cutoff can have its own finite type. The weighted norm estimate allows zero weights.

| Manuscript | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `idle` | Summing growth weights and ordered products over distinct parts gives the rate at their total. |
| Lemma 2 | `quietLimit` | The product of no-birth probabilities converges to five pi over eighteen. |
| Lemma 3 | `blockStep` | For a nonempty finite set of positive initial masses the product formula satisfies the colored recursion. |
| Proposition 4 | `blockUnique` | The recursion and initial condition uniquely determine the mass formula. |
| Lemma 5 | `flow` | For a strictly upper triangular matrix and compatible row weights, the determinant equals one plus the sum of the weights. |
| Theorem 6 | `sectionLimit` | Finite determinants converge to the specified ratio under the row identities and normalized weight limit. |
| Lemma 7 | `weightedSchur` | Nonnegative matrices satisfying row and weighted column bounds obey the square norm estimate. |
| Lemma 8 | `factorialBound` | A convolution of factorials over nonnegative parts is bounded by a power of three times the factorial of the total. |
| Lemma 9 | `scaleDelta` | The difference of consecutive factorial ratios has the displayed formula at and above the width. |
| Lemma 10 | `scaleLimit` | Multiplying the factorial ratio by the corresponding power gives limit one. |
| Theorem 11 | `truncate` | For a converging sequence the one-step estimate implies the finite truncation bound. |
| Theorem 12 | `sharp` | For a converging sequence an asymptotic ratio of successive losses transfers to the normalized tail. |

## Limits of the formal results

The factorial convolution `factorialMass k m` sums over $k+1$ parts. The scale `scale l n` is $a_n$ for $n\ge\ell$, using natural subtraction. Theorems 11 and 12 apply to arbitrary real sequences $S$ converging to $P$. Theorem 11 assumes the displayed upper bound on each successive difference from level $\ell$ onward. Theorem 12 assumes convergence of the ratio of differences to a given constant. Finitely many initial values of this ratio do not affect the limit.

The identification with the graph process, inversion on set partitions, derivation of the row and survival identities, trace class argument and determinant limit on the Hilbert space are manuscript arguments. The applications of the tail theorems use the manuscript's terminal history decomposition and singleton insertion estimate. The probability enclosures use exact arithmetic in the [finite checks](../checks/verify.py).
