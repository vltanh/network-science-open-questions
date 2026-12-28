# Formal statements and scope

The [Challenge](../lean/palomar/TopLine/Challenge.lean) and [Solution](../lean/palomar/TopLine/Solution.lean) use the namespace `TopLineChallenge`. See the [library](../lean/TopLine), [proof dependencies](paper_routes.tsv) and [manuscript](paper.pdf).

## Definitions

The coefficient functions `one` and `two` are $B(m,v)$ and $C(m)$. The functions `left` and `middle` are $A$ and $D$ after elimination. The variables $q,a,b,c$ are consecutive row entries, and $z$ in Theorem 1 is the previous level term. Real variables allow the recurrences to be used without integrality assumptions.

The normalized factorials $L_j(k)$ for $j=1,2,3$ are `firstMoment`, `secondMoment` and `thirdMoment`. Their index is a natural number. In Lemma 5 the weights are arbitrary nonnegative reals on a finite type. In Lemma 7 the functions `model` and `shift` are the moment product and the ratio between consecutive moments. The function `hazard` takes the kernel edge count, so the leading rate at excess $r$ is `hazard (3*r)`. The unrestricted ratio $A_1(r)$ is `adjacent r`, and the finite product over $1\le i<r$ is `product r`.

## Statement map

| Manuscript | Lean | Content |
| --- | --- | --- |
| Theorem 1 | `eliminate` | Eliminate the preceding level from the marking and excess identities. |
| Lemma 2 | `coefficients` | The recurrence coefficients have uniform quadratic bounds. |
| Lemma 3 | `cubic` | The last entry is controlled by the first entry and the size parameter. |
| Lemma 4 | `factorials` | The first two normalized factorials are controlled by the third and the scale. |
| Lemma 5 | `moments` | Nonnegative finite weights preserve the factorial estimate. |
| Lemma 6 | `ratio` | A moment bound one column ahead yields the backward ratio inequality. |
| Lemma 7 | `mixture` | The proposed moment product has the required initial value and shift. |
| Lemma 8 | `dirty` | The mass fraction of the lower transitions is controlled by adjacent ratios. |
| Lemma 9 | `hazardBound` | The conditional failure formula differs from the leading value by the stated bound. |
| Lemma 10 | `harmonic` | The costs at unit steps along any increasing path obey a harmonic bound. |
| Theorem 11 | `accumulated` | The total absolute loss error is bounded by twice the sum of the local absolute errors. |
| Lemma 12 | `normalized` | A lower bound on the comparison sequence controls changes in the normalized error. |
| Lemma 13 | `coefficientsOne` | The unrestricted and safe recurrences simplify at the first lower coefficient. |
| Theorem 14 | `correction` | The normalized coefficient difference has the stated product formula. |
| Theorem 15 | `exchange` | A tail bound valid eventually at each index suffices for limit exchange. |

## Quantifiers and limits

Lemma 6 is a cross-multiplied inequality and does not require a positive denominator. Lemma 10 takes a nondecreasing path on natural indices and imposes size bounds only on the indicated half-open interval. Theorem 11 and Lemma 12 quantify over real sequences starting at index zero. The application uses $i=r-1$ at excess $r$. Theorem 14 starts at $r=1$. Theorem 15 concerns real arrays with pointwise convergence as $n$ tends to infinity. Its tail bound may start at a different $n$ for each fixed $r$.

The manuscript derives the recurrence inputs and factorial-moment identity from the generating functions. It establishes tightness, moment determinacy and convergence, identifies the surviving and unrestricted masses with the graph probabilities, applies the finite estimates, and evaluates the gamma asymptotics and final correction. The Lean statements omit those identifications and analytic applications. The [checks](../checks/verify.py) compare independent exact probability calculations on finite examples.
