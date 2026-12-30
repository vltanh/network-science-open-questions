# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/PerfectMark/Challenge.lean) · [Solution](../lean/palomar/PerfectMark/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `PerfectMark`. The comparison namespace is `PerfectMarkChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `repeated` | A weighted sum of squares bounds an individual square and the weighted fourth moment under a multiplicity lower bound. |
| Lemma 2 | `duplicate` | Squaring a finite average removes a bounded factor by duplicating the complementary input. |
| Lemma 3 | `projected` | Averaging products against a bounded projection kernel leaves squared correlations. |
| Lemma 4 | `marked` | The closed form of the cyclic marking mass is at most one with exponentially small deficit. |
| Lemma 5 | `markedTilt` | The product bound for exponentially tilted component masses holds for every finite list. |
| Lemma 6 | `collision` | For a fixed slot the exceptional partner equations for two involutions have at most four solutions in total. |
| Lemma 7 | `transport` | The scalar flow solves the quadratic evolution equation and has the stated logarithmic primitive. |
| Lemma 8 | `contraction` | The centered matrix Euler step contracts entrywise maximum errors under the row and column bounds. |
| Lemma 9 | `likelihood` | An absolute error in a finite likelihood transfers with the indicated scale against nonnegative test functions. |
| Lemma 10 | `weightedPoisson` | The generating series of a Poisson variable and its derivative have the specified exponential sums. |
| Lemma 11 | `atom` | A sum of products omitting one position bounds the error of replacing scalar weights. |
| Lemma 12 | `hazard` | The single and shared path exponents combine to the correction for even cycles. |
| Theorem 13 | `secondMoment` | The infinite short-cycle series for the perfect factorization shifts sums to the logarithm of the predicted normalized second moment. |

The finite sums allow nonnegative weights in place of probabilities wherever normalization is unnecessary. Projections enter through their entrywise bound in Lemma 3. In Lemma 4 the definition uses the real cosine and exponential expression. The cyclic word enumeration and the exponential series extraction are manuscript arguments. In Lemma 8 the error is an arbitrary nonnegative upper bound for entrywise differences. In Lemma 10 the derivative series is reindexed to start at the term with one marked point. In Theorem 13 the cycle length is one more than the summation index.

The main theorem and Theorems A, B and C remain manuscript proofs. Lean does not cover the representation theory, the polynomial projection, conditional laws of the marked matchings, concentration, the joint Poisson approximation, the asymptotic survival and calibration calculations, Vine's ordinary factorization estimate or the application of small subgraph conditioning. The finite enumeration is a separate computational check.
