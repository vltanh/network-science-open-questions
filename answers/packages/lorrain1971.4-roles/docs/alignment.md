# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/RoleRepair/Challenge.lean) · [Solution](../lean/palomar/RoleRepair/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `RoleRepair` and the comparison namespace is `RoleRepairChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `category` | A surjective projection preserving incidence bits and product values including undefinedness descends the category laws. |
| Theorem 2 | `quotient` | Compatible kernels of surjective maps give a category on the class names and a projection to it. |
| Theorem 3 | `canonical` | The actor profiles and limiting label relation form the coarsest compatible pair. |
| Lemma 4 | `penalty` | Raw edit distance plus discrepancies visible through the report bounds the observable error. |
| Lemma 5 | `sound` | Compatible within-class pairs pass every threshold test under the observable budget. |
| Theorem 6 | `decoder` | The actor relation and every stage of role refinement are recovered under the stated multiplicity and error conditions. |
| Theorem 7 | `refine` | Any compatible competitor within the observable budget refines both canonical partitions of the clean table. |
| Theorem 8 | `agreement` | Competitors fitting the same recovered partitions agree on all incidence bits and product classes. |

The structure `Table` uses one Boolean per ordered label and actor pair, and `Option M` for product values. Its predicate `Laws` requires occurrence, definedness precisely on composable pairs, inclusion of the endpoints of realized chains, and associativity on realized triples. The predicate `Projects` uses exact pullback of bits and an equality of partial products after mapping labels. A projection gives a lossless functor in the social network sense. For general reductions the quotient data pulled back to the original indices serve as a compatible table in the error estimates.

The term `dist X D R` is the observable discrepancy of the manuscript. At equality of raw labels (`R = Eq`) it is the raw Hamming distance. The condition `margin` uses the bounds in equation (1). The last alternative, refinement of the limiting relation by stage zero, gives equality because the limiting relation is an intersection including stage zero. The proof works for arbitrary finite input arrays in the error estimates. Only the category descent and quotient construction require the category laws.

The finite search and optimization consequence, round bound, optional converse and identity conventions, majority implementation, sharp examples and interpretation for Boolean generators are manuscript arguments. The executable [decoding](../checks/recover.py) and [enumeration](../checks/search.py) checks exercise these cases on finite examples.
