# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/RangeTail/Challenge.lean) · [Solution](../lean/palomar/RangeTail/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The finite inequalities use real arithmetic and sums or products over finite types. In the arrays the state index comes first. Time index `i` in `p`, `B`, `Y` and `H` is observation $i+1$. The value `U v i` refers to survival through the first $i$ observations, and `Z p i` multiplies exactly the corresponding factors. The expression `loss` includes missed discoveries as $U_i-U_{i+1}-Y_i$ and the cost of using the survival indicator at an earlier time.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `concentration` | A finite probability mass, bounded increments and nonpositive means against nonnegative functions of the preceding increments give the stated tail. |
| Lemma 2 | `mass_charge` | The observed mass on a large forward transition is bounded by discrepancies in both directions. |
| Lemma 3 | `choose_scale` | A budget per vertex and positive thresholds give one index with few exceptions. |
| Lemma 4 | `weight_power` | For a single state the tilted product is positive and at most the ordinary survival product raised to the tilt. |
| Lemma 5 | `survival` | A stopped reciprocal product gives the survival comparison for one state with missed and delayed observations. |
| Lemma 6 | `profile_le` | The tangent inequality for the exponential gives the lower envelope for total tilted weight. |
| Lemma 7 | `thinning` | Successively fixing binary decisions produces a subset attaining the mean penalized score. |
| Lemma 8 | `sparse_test` | A large scalar product has a witness using at most the score bound divided by the cost. |
| Theorem 9 | `certificate` | A deficit relative to the exponential profile beyond the explicit losses yields a sparse witness. |

## Hypotheses and limits

The concentration proof tests the increment against every nonnegative function constant on fibers of the preceding increment history. This is the finite conditional mean condition in the paper. The exponential tilt is one such test. The result applies separately to each nonempty residue class. The proof of the survival bound uses the first time at which the ordinary product crosses the cutoff, or the horizon. The thinning proof fixes one decision by comparing the two resulting values, including the cost. Multiplicities of identical factors are allowed because the subset is of time indices.

The comparator concerns the numbered finite results. The main theorem on Markov chains is a manuscript proof. In particular the Lean statements do not build a chain from a transition matrix or supply the application of concentration to stopping times. Conditioning, time reversal, the diagonal power and block estimates, the deterministic choice of eligible states, construction of the prediction windows, control of total loss, the multiset bound, the asymptotic argument and the examples lie outside the formal comparison. The [executable checks](../checks/verify.py) test concrete paths and matrices with exact rational arithmetic.

The cited results on full coverage motivate the question. The proof of the range bound uses no full coverage theorem as a premise. The proof dependencies among numbered statements are checked against the manuscript. Expert review of the stochastic argument remains open.
