# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/Critical/Challenge.lean) · [Solution](../lean/palomar/Critical/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `Critical`. A row is a hidden triple of positions indexed by `Fin 3`. The support relation uses the sets of rows met by extra triples through each position. The rank argument treats a row as a pair of free coordinates after its sum is fixed.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `equalPair` | The sum of squared marginal masses gives the collision formula. |
| Lemma 2 | `fibres` | A likelihood bound and a bound on each fibre control the mass of a finite event. |
| Lemma 3 | `survives` | Every supported subset survives each forced deletion. |
| Lemma 4 | `contraction` | The nonnegative fourth-power recursion from a small initial value tends to zero. |
| Lemma 5 | `touches` | Surjective projections onto coordinate pairs force the incidence lower bound on a sparse basis. |
| Lemma 6 | `pivotBound` | Projection onto the free variables bounds the number of solutions when the pivot map is injective. |
| Lemma 7 | `smallSet` | The rank inequalities control the powers in the small-set sum. |
| Lemma 8 | `treeEnergy` | At each binary splitting level the squared norm decreases by at most a factor of two. |
| Lemma 9 | `traceBound` | An aggregate lower bound on the trace controls exceptional eigenvalue pairs. |
| Lemma 10 | `entropyPeak` | The line of slope $\log(u(1-u))$ supports the rate on the entire unit interval. |

Identifying the marginal law, choosing the typical events, extracting the basis and applying the trace estimate are manuscript arguments. The Poisson and branching limits, circulation volume, first moment estimate, inverse weighting and final probabilities are outside Lean. The [integer computation](../checks/critical.py) of the finite iteration before Lemma 4 is separate.
