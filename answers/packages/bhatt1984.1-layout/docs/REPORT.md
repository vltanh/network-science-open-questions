# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/DelayLayout) · [Challenge](../lean/palomar/DelayLayout/Challenge.lean) · [Solution](../lean/palomar/DelayLayout/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Model

In [Defs](../lean/DelayLayout/Defs.lean), a profile averages four translated values at each step. The translations are permutations, indexed from zero. The contrast is the sum of the squared deviations before averaging. A family of tests takes a nonnegative weighted sum of contrasts with a further shift per test and level.

A journey stores real distances from the starting representative, an upper bound on each outward step, a base scale and candidate first passage times. The predicate named `first` imposes both the hit and the strict pre-hit inequalities. A jump requires a bound of at least the radius divided by $L+1$ at a step starting inside twice that radius. A score is rough if it controls half the squared increments of a trace with excursion at least $1/(16M)$.

## Correspondence

The comparator uses `DelayLayoutChallenge`. The [audit](../lean/scripts/Audit.lean) checks the library and Solution. The declarations below belong to `DelayLayout`.

| Manuscript | Declaration | Argument |
| --- | --- | --- |
| Lemma 1 | `telescope` | Sum the squared changes of translated averages |
| Theorem 2 | `budget` | Bound weighted contrast scores at all selected starts |
| Lemma 3 | `chord` | Compute the variance of the duplicated half slopes |
| Lemma 4 | `fit` | Fit corner values using the two diagonal discrepancies |
| Lemma 5 | `midpoint` | Propagate the endpoint errors across a midpoint |
| Lemma 6 | `crossing` | Find an index outside the owner set and apply the intermediate value theorem |
| Lemma 7 | `passage` | Start one step before the first passage and bound an outward step |
| Lemma 8 | `excursion` | Use Cauchy–Schwarz on the increments of a trace |
| Theorem 9 | `obstruction` | Compare the sum of first passage increments with the total score |
| Theorem 10 | `squareBound` | Bound the number of dyadic levels from the density and time inequalities |
| Lemma 11 | `slopes` | Realize a profile of adjacent slopes on an abelian group |
| Lemma 12 | `squares` | Realize a profile of square averages on an abelian group |

## Geometric application

The proof of Theorem 10 is conditional on the hypotheses in [Obstruction](../lean/DelayLayout/Obstruction.lean). In particular each jump at a selected starting point must have a rough score. The manuscript proves this by a geometric contradiction. Low scores give high density in fine cells and a good affine fit on a square. Lattice packing bounds the inverse norm of the linear part. Opposite cells would then supply short grid paths forced through a processor. Lemma 6 proves the continuous crossing step, including the exceptional path index.

The selection of starting points, the layout of the graph, the choice of shifted tests for all cells and chords, the estimates establishing the roughness hypothesis and the asymptotic area conclusion are outside the Lean claim. Lemmas 11 and 12 give the general group profiles that implement the individual slope and density tests.

## Sources and checks

The model follows [Bhatt and Leighton, Section 6, Problem 3](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-305.pdf), including the restriction against crossing a processor. [Bhatt and Leiserson](https://people.csail.mit.edu/cel/resume/papers/MinWireDelaysVLSI.pdf) give the constant-delay tree example and ask about the area ratio. [Ramachandran](https://doi.org/10.1145/6490.6784) considers inserting drivers in a given layout. [Vitányi, Section 5.1](https://ir.cwi.nl/pub/6352/6352D.pdf) charges area proportional to squared wire length. That hypothesis is absent here. [Orponen, Theorem 1.1](https://arxiv.org/abs/1811.01702) discusses a related affine approximation principle. The discrete estimates have self-contained proofs.

The [exact tests](../checks/layout.py) construct the grid and H-tree for exponents zero through six. They reject repeated tracks or nonincident contacts with vertices and check degrees, size and graph distances. They test first passages including ties and retreats, evaluate translated profiles with rational arithmetic on a periodic grid and check the crossing constants.
