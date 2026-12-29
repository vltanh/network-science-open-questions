# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/StarClock/Challenge.lean) · [Solution](../lean/palomar/StarClock/Solution.lean) · [Proof dependencies](paper_routes.tsv)

In `StarClock`, the finite type `V` consists of the leaves. Write `k = r - 1` and `l = n - r`. Functions on finite subsets are constrained on the indicated layers only. The predicates `Upper` and `Lower` are equations (1) and (2). A `Mode` has a nonzero value on one of the layers. The predicate `Second` asserts attainment below one and maximality among real modes other than one.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `flat` | Constancy on the upper layer by maximal exchange and connectivity. |
| Lemma 2 | `exclude` | Exclusion of a positive mode above the threshold except at one. |
| Lemma 3 | `attain` | Construction of a nonzero mode using opposite leaf weights. |
| Lemma 4 | `rootFacts` | Larger root, sign conditions and gap identity. |
| Theorem 5 | `exactSecond` | Algebraically second eigenvalue of the layer equations for every admissible denominator. |
| Theorem 6 | `degreeGap` | Degree selection, strict lower bound, sharp upper bound and its equality case. |
| Theorem 7 | `particleGap` | Uniform particle selection, strict lower bound, sharp upper bound and its equality case. |

The bounds on the expression for the gap allow real parameters at least one. Derivation of the layer equations from the particle rules, detailed balance, the finite spectral interpretation, the uniform limits and the one-particle observation are manuscript arguments. The [exact checks](../checks/star.py) enumerate attempted moves and factor characteristic polynomials independently.
