# Formal scope

The [manuscript](paper.pdf) treats [Tanner's question](https://doi.org/10.1137/0605030) for simple regular bipartite graphs at a prescribed size cap. The [challenge](../lean/palomar/QuadrangleLift/Challenge.lean) uses a relation between copies of a finite type. Input and output labels name distinct vertices even when they use the same value.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `chart` | The explicit chart has the specified cardinality, degree on both sides and length-three walk property. |
| Lemma 2 | `grid` | An input set of twice the degree meets at most the degree squared in lines. |
| Lemma 3 | `permutation` | A hypergeometric power bound counts permutations sending a set into a target. |
| Lemma 4 | `rectangle` | A product over the prescribed fiber pairs bounds the number of trapped lifts. |
| Lemma 5 | `term` | An integer inequality suffices for geometric decay of a term of the union bound. |
| Theorem 6 | `existence` | The numerical test guarantees a regular lift with strict expansion on both sides. |
| Theorem 7 | `separation` | A quadrangle certificate and a competing lift separate at degree $18$ and cap $36$. |

## Mathematical correspondence

The chart has a point label and a line label for each string of length at most three in the finite field, including the empty string. The code represents the lengths by nested options. Its function `line` gives the table in the article, with `none` for the fixed line. The proof of `chart` inverts the table and exhibits a walk for every pair by field arithmetic. The projective coordinates in the paper give an independent interpretation. At side size $d+d(d-1)^2$, the walk property forces all nonbacktracking routes of length three from a point to end at distinct nonadjacent lines, giving girth eight and diameter four as in the paper.

The graph relation `lift` matches each pair of fibers by a permutation. The finite set `trapped` counts lifts mapping all neighbors of a specified set into a specified target. The bounds use cardinalities over the uniform finite sample space. The proof of `permutation` compares all source sets of a common size by injecting the admissible permutations, and then double counts the pairs. The proof of `existence` takes a union with the image under inverse transposition. The successful lift is existential.

For nonempty sets through the given cap, `Above` means the strict inequality $|\Gamma(S)|>a|S|$. The relation `Beats` compares the same side size and degree, requires failure of `Above` in the chart's point orientation and success in both orientations of the lift. At the stated field size the witness in `grid` has exactly $36$ points. This gives the same strict comparison for the minimum neighborhood at size exactly $36$.

The projective identification and deduction of the graph distances, the Mantel argument, the examples at other field sizes, the dual profile, and the sharp asymptotic estimates are manuscript arguments. The [proof routes](paper_routes.tsv) concern the numbered results.

## Checks and context

The [finite checks](../checks/lifts.py) test the chart degrees, reachability and grid subsets in prime fields and binary extension fields through order $17$. They exhaust the profiles through size six in orders two and three, including both orientations, and evaluate the doubled union bound by rational arithmetic. For small lifts they enumerate the permutations and test every rectangle and collision threshold.

[Gács and Héger, Theorem 4.5](https://doi.org/10.55016/ojs/cdm.v3i1.61998) describe the regular pairs in this geometry. [Payne and Rodgers, Section 1](https://cage.ugent.be/`mrodgers/papers/Doublek.pdf) give the distinction between even and odd orders. [Silberstein and Etzion, Theorem 31](https://doi.org/10.1109/TIT.2015.2442231) compute neighborhood minima at sizes three and four. [Hsieh et al., Theorem 2.2](https://arxiv.org/abs/2504.15087v1) construct explicit families with two-sided lossless expansion at constant degrees. The draft compares actual neighborhood minima at the parameters of the quadrangle. Priority for this comparison and the asymptotic formula remains open to review.
