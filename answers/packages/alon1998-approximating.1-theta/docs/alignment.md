# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ThetaCube/Challenge.lean) · [Solution](../lean/palomar/ThetaCube/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `ThetaCube`. The comparison namespace is `ThetaCubeChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `frequencies` | Signed level terms with geometric lower bounds and a middle error leave positive mass. |
| Lemma 2 | `smallKeep` | A relation thinning every large set has few vertices retaining too many choices. |
| Theorem 3 | `wordBound` | The number of avoiding ordered words is bounded by induction on the number of restrictions. |
| Lemma 4 | `productCount` | The count for a disjunctive product is at most the product of the counts. |
| Theorem 5 | `sample` | A strict first moment inequality gives a list with no avoiding injected word. |
| Lemma 6 | `powerPair` | Inner products of coordinate tensors factor exactly. |
| Theorem 7 | `construction` | Thinning and an explicit finite inequality give tensors with the required length, common projection, orthogonal pairs and total handle sum. |
| Lemma 8 | `cubic` | The weighted cubic identity holds on triangle-free support. |
| Lemma 9 | `direction` | The directional cubic estimate follows from scalar hypotheses on weighted sums. |
| Lemma 10 | `optimize` | The cubic constraint bounds 432 times the cubed product by one. |
| Lemma 11 | `split` | The weighted double sum is bounded by a sum over neighborhoods with a diagonal correction. |
| Theorem 12 | `propagate` | A triangle-free mixed moment bound and quadratic inequalities propagate to the moment bound on clique-free support. |
| Lemma 13 | `hexagon` | A certificate constant on the allowed off-diagonal support bounds the trace-normalized objective. |

The relation in Theorem 7 is arbitrary subject to the stated thinning and orthogonality hypotheses. The words include repeated letters. A sample selects distinct indices through an injection. The finite coordinate type replaces the dimension, the tensor type is a function space indexed by the factors, and natural subtraction implements the nonnegative part in the extension count.

In Theorem 12 the clique parameter is the natural number `l + 4`. Clique exclusion is recursive on the open neighborhood within the set. An empty clique is present in every set. The quadratic hypotheses and the triangle-free hypothesis are universal over subsets as in the paper. In Lemma 8 the absence of triangles is written as vanishing of triple products for pairwise distinct indices.

The main theorem and lettered theorems are manuscript proofs. The cube eigenvalue and moment estimates, choices of parameters, bipartite argument, application of Gram projections, scalar integration, geometric projector and asymptotic corollaries are outside the formal comparison. The hypothesis of Lemma 13 includes the sign of the matrix inner product. The theorem does not construct the projector.
