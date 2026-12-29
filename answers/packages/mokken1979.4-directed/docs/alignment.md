# Reading the formal statements

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/DirectedClan/Challenge.lean) · [Solution](../lean/palomar/DirectedClan/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The declarations below have namespace `DirectedClanChallenge` in the statement file and `DirectedClan` in the library. A digraph is a binary relation. A step in `Near` may wait, so a length parameter encodes an upper bound. All pair conditions are ordered. Both maximality conditions quantify over every superset.

| Result | Declaration | Interpretation |
| :--- | :--- | :--- |
| Theorem 1 | `ordinary` | At equal indices, the two maximality conditions are equivalent to ambient maximality and the induced diameter bound. |
| Lemma 2 | `minimum` | A core of induced diameter D contains an injective image of the residues modulo D+1. |
| Theorem 3 | `ceiling` | Every profile satisfies the midpoint, single path and joint path bounds when the two diameters differ. |
| Lemma 4 | `distances` | The induced and ambient distance bounds in the examples are exactly cyclic distance and its truncation. |
| Lemma 5 | `outside` | Witnesses on the core bound the two distances of a private point from below. |
| Lemma 6 | `terminals` | An enlargement of bounded diameter has both terminal interior points of each path it uses. |
| Lemma 7 | `cluster` | Every used path ends within the required cyclic distance behind a fixed used start. |
| Theorem 8 | `barrier` | The extremal terminal prevents all strict enlargements at the induced threshold. |
| Theorem 9 | `realization` | The directed cycle construction realizes every admissible tuple. |
| Theorem 10 | `classification` | The numerical conditions are equivalent to existence in a finite loopless digraph. |
| Corollary 11 | `equalBound` | Equal thresholds imply the stated bound on the increase in diameter. |
| Corollary 12 | `equalSharp` | A profile achieving the bound exists at every positive equal index. |

In `Profile`, each actual diameter is the least possible bound of its kind. The governing indices may be larger. In the construction `Core D` is `Fin (D+1)` and `Base D a` is the range of its left injection. A `Port` is an ordered pair needing a private path. Position $j$ along that path has Lean index $j-1$. The proofs of distances and maximality use functions decreasing by at most one per arc to certify lower bounds.

The formal results cover nonempty sets, with no extra size filter. The manuscript supplies the auxiliary graph interpretation, the size-filter variation, the long cycle attachment, individual pair detours and the examples of disjoint families.
