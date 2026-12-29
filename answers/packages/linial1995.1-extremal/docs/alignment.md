# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/GraphExtrema/Challenge.lean) · [Solution](../lean/palomar/GraphExtrema/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The profile at z uses the order (a,b,c) and the signed difference r. The predicate `realizes` requires a finite set of real functions that are globally 1-Lipschitz and attain every distance between distinct points of the designated finite subset. Finite evaluation gives the supremum norm embedding.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `selectProfile` | A common cyclic order and distance difference for a large subset. |
| Theorem 2 | `coverTriple` | The two explicit functions extend the realization to include all three pivots. |
| Theorem 3 | `compress` | Recursive threshold and coordinate bound for a metric space with a finite difference set. |
| Lemma 4 | `separate` | Norming functionals take the same midpoint value on common neighbors. |
| Lemma 5 | `blocks` | Sum of image dimensions plus common kernel dimension bounded by the ambient dimension. |

The conversion from the recursive threshold to a graph diameter bound, its asymptotic evaluation, and the application to complete multipartite graphs are in the paper. The equilateral dimension bound used there is Proposition 5.4 of Linial, London and Rabinovich. These steps are outside the comparator.

[Integer tests](../checks/metric.py) evaluate all the coordinates and compare the distances.
