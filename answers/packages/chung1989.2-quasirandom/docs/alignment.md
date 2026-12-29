# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/RootTest/Challenge.lean) · [Solution](../lean/palomar/RootTest/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The declarations live in `RootTest`. Comparison targets use the same names in `RootTestChallenge`. The correspondence covers the numbered statements. Each comparison uses the parameters of the paper as explicit inputs.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `gluing` | Expansion of the sum of squared deviations on finite root and extension index sets. |
| Lemma 2 | `transferZero` | A symmetric operator and intervening strictly positive quadratic forms preserve the kernel of the operator. |
| Lemma 3 | `monotoneScores` | Sign and logarithmic inequalities for equal positive power products. |
| Theorem 4 | `positiveRows` | Finite row uniqueness from a nonnegative pairing on the difference. |
| Theorem 5 | `scalingRows` | Finite row uniqueness for symmetric nonnegative matrices with even walks and dominant first exponent. |
| Theorem 6 | `cancellation` | Existence of a nonzero cancellation parameter at most three fifths for consecutive path lengths. |
| Lemma 7 | `normalize` | The common value can be scaled to the random density within the graphon range. |
| Lemma 8 | `gap` | Numerical threshold from the row norm and mixed difference bounds supplied as hypotheses. |
| Theorem 9 | `sampleObstruction` | Existence of a violating outcome given the finite expectation bounds. |

The recursive `transfer` inserts a leading composition with the symmetric operator and the first multiplier for each list entry. The linear maps need no continuity hypotheses. The real inner product space in Lemma 2 need not be finite dimensional. For the finite score results `act` is ordinary matrix action and `equalScores` compares the products coordinatewise. On a symmetric nonnegative matrix, `evenReach` uses chains of pairs sharing a positive neighbor, equivalent to splitting an even walk into consecutive pairs of steps.

The scalar polynomials `same` and `opposite` denote the expressions S and O. At odd short length their roles for equal and different terminal signs are reversed. The value `isolation e A` is the threshold in Section 5 with p equal to one half. The finite probability space in Theorem 9 uses explicit nonnegative weights summing to one.

The limit representation, analytic extensions of finite row comparisons, transfer applications, construction of graphons from the scalar parameters, mixed difference estimates and sampling from a graphon are outside the Lean statements. In particular the formal comparison alone does not establish the graph classifications or certify a particular finite search.
