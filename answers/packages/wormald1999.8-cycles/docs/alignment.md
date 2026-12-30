# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/CycleVariance/Challenge.lean) · [Solution](../lean/palomar/CycleVariance/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `CycleVariance`. The comparison namespace is `CycleVarianceChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `pairing` | Counting simultaneous compatibility gives the second moment sum over pairs of assignments. |
| Theorem 2 | `rows` | Equality in the row bound propagates collinearity from active words to the full matrix by connectivity. |
| Lemma 3 | `lowerChannel` | Nonnegativity of the square of the sum bounds the common cross moment. |
| Lemma 4 | `stable` | Products of the permitted eigenvalues give uniformly positive transverse factors. |
| Lemma 5 | `absorb` | A product of gradient bounds is absorbed by the losses at the two arguments. |
| Theorem 6 | `logKernel` | The convergent bilinear cycle series equals minus half the log of the product of transverse eigenvalue factors. |
| Lemma 7 | `poisson` | The infinite Poisson likelihood inner product has an exponential sum. |
| Lemma 8 | `predict` | A forecast depending only on the observed label has excess risk equal to its squared error from the conditional mean. |
| Lemma 9 | `fixedChannel` | The fixed composition matrix acts by a common scalar on the orthogonal complement. |
| Lemma 10 | `hamilton` | The squared Hamilton cycle shifts sum with the cycle rates to the predicted logarithm. |
| Lemma 11 | `shared` | The common cycle count factors are bounded by their initial factor. |
| Lemma 12 | `residual` | Orthogonality of a statistic to all forecasts gives a lower bound on residual squared loss. |

In `rows`, proportionality is vanishing of all row minors. The predicate `inWord` records the rows used by a word. Connectivity is expressed by propagation of all predicates constant across each positive weight word. The collinearity implication for a saturated word is a hypothesis. The application uses the complex norm attainment theorem of Carando and Rodríguez and positivity on the maximizing set. The spectral series are indexed from zero with cycle length one greater than the index. The finite projection statements encode the observed data by a real label.

The main theorem and Theorem A are manuscript results. Lean does not verify the Gaussian representation and localization, the multilinear norm theorem, the spectral interpretation of the product, probability limits, transfer to simple graphs, graph specialization, path contraction or the counterexample calculations. The Python computations are separate checks.
