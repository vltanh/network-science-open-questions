# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/EdgePoles/Challenge.lean) · [Solution](../lean/palomar/EdgePoles/Solution.lean) · [Proof dependencies](paper_routes.tsv)

Edges are pairs satisfying the incidence predicate. The operators `first` and `second` sum over their respective stars and subtract the edge value. The mask `put` extends edge functions by zero. The concrete graph omits the pair (2,2).

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | `negative` | Nonzero signed edge functions, generator actions, equality of the factors and distinction of the first actions. |
| Theorem 2 | `simple` | Absence of nontrivial common invariant complex subspaces. |
| Theorem 3 | `separate` | Different weight sums with the first nonzero obstruct similarity. |
| Lemma 4 | `atPole` | Evaluation of the characteristic polynomial of the negative product at a diagonal entry. |
| Theorem 5 | `prescribe` | Exact polynomial under the distinctness and residue conditions. |
| Theorem 6 | `embedding` | Injectivity and both intertwining identities under the signed star conditions. |

In `Signals` the vertex sums and the edges recovering the coordinates are hypotheses. The distinguished coordinate of Section 3 is `none`. The maps `action` and `diag` use vector coordinates, while `sumRank` and `Matrix.diagonal` are their matrices.

The manuscript gives the covering argument, the graph properties, the interpretation of an invariant line as an irreducible representation, and the semiregular exception. Section 4 proves positivity, scaling and simultaneous realization of the prescribed spectra. These arguments, including the direct linearity of the lift, lie outside the comparator. [Exact checks](../checks/stars.py) exercise the construction on finite examples.
