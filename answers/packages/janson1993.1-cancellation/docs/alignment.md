# Formal statements and scope

[Manuscript](paper.pdf) · [Definitions](../lean/MarkedSkeleton/Defs.lean) · [Challenge](../lean/palomar/MarkedSkeleton/Challenge.lean) · [Solution](../lean/palomar/MarkedSkeleton/Solution.lean)

## Objects and labels

The [question](https://doi.org/10.1002/rsa.3240040303) concerns cancellation when summing the contributions of the original kernels. For fixed positive excess $r$, the [manuscript](paper.pdf) groups signed permutations of the edge labels by a second reduction. Its retained marks are positions with nonempty decoration.

The power series `packet` and `ghosts` over $\mathbb Q$ are $F$ and $V$ in (3). A cyclic packet with $j+1$ labels has $j!$ orders and exponential weight $(-1)^j/(j+1)$. A deleted loop packet has an extra factor $-1/2$. The series `active n e` records the number of active packets for a fixed simple support on $n$ vertices with $e$ pairs. The integer $k$ is the active excess plus one. `mass r k q` is $b_{rkq}$ in (4) for $k\le r+1$. Lean uses natural subtraction for indices beyond this range. The finite sum in `regroup` uses only the required indices.

In `regular r` the triple $(k,q,v)$ records active excess plus one, marks and surviving vertices. Neither unmarked trees nor unmarked unicycles are in this set. A single marked vertex is allowed even at $k=0$. The domain includes triples with $q>v$ whose graph weight is zero. The array $A$ in `assembled` and `numerator` ranges over all rational-valued assignments on this discrete index. Its entries specialize to $a_{kqv}$, the normalized compensation totals in Section 4. The rational argument $z$ of `rooted` corresponds to $\zeta$.

## Correspondence

Declarations lie in `MarkedSkeleton`. The comparison statements use `MarkedSkeletonChallenge`. The [dependencies](paper_routes.tsv) refer to the manuscript labels.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `eraseLoops` | Color choices on a nonempty finite set of loop packets have signed sum zero, after the common weight is removed. |
| Lemma 2 | `erasePair` | Signs of permutations of a finite cell sum to zero when it contains distinct labels. |
| Lemma 3 | `restore` | Toggling the fictitious position preserves the ordered content and reverses sign away from the empty pair. |
| Lemma 4 | `support` | Substitution in the active inventory on a fixed support gives a single monomial after the deleted loops are included. |
| Lemma 5 | `marking` | The coefficient for $n>0$ vertices is the binomial sum over nonempty vertex decorations. |
| Theorem 6 | `regroup` | For $n>0$ and $e+1\ge n$, the marked expansion on each fixed support equals the indicator of $e=n+r$. |
| Lemma 7 | `noUnmarkedCycle` | The contribution with $k=1$ and $q=0$ vanishes at positive excess. |
| Lemma 8 | `cap` | The degree and mark conditions imply membership in the finite index set. |
| Lemma 9 | `alternating` | Multiplication by $(-1)^m$ makes every positive-degree coefficient of the reciprocal strictly negative. |
| Theorem 10 | `cancellation` | All rational skeleton arrays give the same value at the pole after clearing the denominator, with strict sign and the numerator degree bound. |

## Scope

The input to Theorem 6 consists of natural numbers, and connectivity supplies $n\le e+1$ in the paper. Lemma 8 takes a degree sequence on `Fin v` and a set of marks satisfying the degree hypotheses and the exact sum $2(v+k-1)$. For $r>0$ its upper bound $\max(1,2(k+q)-2)$ is at most $2r$.

Theorem 10 proves equality at all rational $\zeta\ne-1$, a polynomial degree bound and the nonzero value of the cleared numerator at $-1$. The manuscript interprets this as a rational function identity and substitutes the tree series. The labelled counting interpretation, pruning and suppression with marks, expansion of the marked skeleton with its factorial and loop weights, the simple pole coefficient and the example are manuscript arguments.
