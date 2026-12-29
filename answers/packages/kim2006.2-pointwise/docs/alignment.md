# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/RankTilt/Challenge.lean) · [Solution](../lean/palomar/RankTilt/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [shared definition](../lean/RankTilt/Defs.lean) gives the alternating difference of weights under a pair of permutations.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `product` | Control the expected product of perturbations by the squarefree moments. |
| Lemma 2 | `difference` | Sum a test changing sign under each swap against a mixed difference of weights. |
| Lemma 3 | `increment` | Bound an exponential increment by its upper endpoint times its length. |
| Lemma 4 | `corners` | Bound a mixed difference of exponential weights using the maximal corner. |
| Lemma 5 | `centered` | Expand a triple product about the common sampling fraction. |
| Lemma 6 | `cover` | Control the square of the cardinality by bounds on weights and reciprocals. |
| Theorem 7 | `normalize` | Transfer upper and lower bounds about a common weight through normalization. |

The rank exchange argument that supplies the moment hypotheses of Lemma 1 is a manuscript proof. The manuscript derives the bounds on swap costs for Lemmas 2 to 4, counts the centred terms for Lemma 5, constructs the cover for Lemma 6 and bounds the one-run masses required by Theorem 7. The Lean assertions concern finite inequalities. The graph-specific pointwise asymptotic theorem remains outside their scope.

The [tests](../checks/orders.py) check transition and path probabilities, forbidden pairs, prescribed-rank exchanges and a nearly blocked case.
