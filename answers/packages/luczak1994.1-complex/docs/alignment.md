# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Excess/Challenge.lean) · [Solution](../lean/palomar/Excess/Solution.lean) · [Proof dependencies](paper_routes.tsv)

In namespace `Excess`, `m r` is the conditional mean at total excess $r$, `T r x` the survival probability at parameter $x$, and `mass T x r` the successive difference giving the point probability. The main theorem takes the following hypotheses.

* `Profile` specifies the initial means, the lower bound for positive excess and inequality (3) of the paper.
* `Mixture` gives a positive mass function by differences of tails and identifies its expectation with $I$.
* `Density` gives positive derivatives of the survival functions and strict likelihood ratio order.
* The mass ratio at excesses two and zero tends to infinity. The mean is continuous with limits zero and one.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `driftSign` | Sign of the increments from the profile inequalities. |
| Lemma 2 | `upper` | The conditional mean lies between zero and its value at excess three. |
| Lemma 3 | `bounds` | Lower and strict upper bounds on the mean of the infinite mixture. |
| Theorem 4 | `overshoot` | Eventual overshoot and failure of monotonicity given growth of the odds and convergence of the mean. |
| Lemma 5 | `mixed` | Scalar inequality for the mixed derivative given the Airy logarithmic derivative bounds. |
| Lemma 6 | `slopeOrder` | Comparison of secants by the Cauchy mean value theorem. |
| Theorem 7 | `transfer` | Summation by parts and strict comparison across adjacent intervals under the profile, mixture and density assumptions. |
| Theorem 8 | `singlePeak` | Existence and uniqueness of a peak and crossing under the strict comparison, continuity and endpoint conditions. |
| Theorem 9 | `critical` | Shape and refutation of monotonicity for an abstract mixture satisfying the stated conditions. |
| Theorem 10 | `certificate` | Explicit lower bound for a parameter at least fifteen given the normalized recurrence inequalities and mixture data. |

For the finite certificate the parameters `a,b,c,d,e` are the normalized weights with indices 1, 7, 11, 15 and 19. The abstract statement `Shape` includes the strict monotonicity on both sides of the peak and the strict comparisons with one on both sides of the crossing.

The random graph limit laws, verification of the profile by generating functions, Airy identities and density comparison, continuity and asymptotic inputs, and right-tail expansion are manuscript arguments. The interval calculation is separate from Lean.
