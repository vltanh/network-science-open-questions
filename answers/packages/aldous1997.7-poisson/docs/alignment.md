# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ExcursionPoisson/Challenge.lean) · [Solution](../lean/palomar/ExcursionPoisson/Solution.lean) · [Dependencies](paper_routes.tsv)

The namespace is `ExcursionPoisson` and the comparison namespace is `ExcursionPoissonChallenge`. Points have natural number indices and real weights. The finite subset sum is `lift`, the operation $D_i$ is `dropAt`, and $B_1,B_2$ are `linear` and `quadratic`. The quadratic sum uses ordered pairs, including the diagonal.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `deletion` | Parameter shift after deleting a length. |
| Lemma 2 | `pair` | Factorization of the joint exponential weight. |
| Lemma 3 | `derivative` | Real derivative in the parameter. |
| Lemma 4 | `firstDrop` | First deletion difference of a subset sum. |
| Lemma 5 | `linearLift` | Weight by the total selected length. |
| Lemma 6 | `quadraticLift` | Weight by the square of total length. |
| Theorem 7 | `generator` | Deletion identity on finite configurations. |
| Theorem 8 | `bound` | Finite bound from first and second differences. |
| Lemma 9 | `palmChange` | Primitive of the parameter bound. |
| Lemma 10 | `steinCost` | Finite weighted moment calculation. |
| Lemma 11 | `signedSquare` | Shifted centered square under finite weights. |
| Lemma 12 | `clipping` | Inequality for a bounded test under finite weights. |

The probabilistic identification, differentiation of expectations, Stein equation, integral bounds, signed expansion, limit arguments and the numerical evaluations are manuscript arguments. The finite weighted calculations have no measure-theoretic hypotheses.
