# Formal scope

The [manuscript](paper.pdf) concerns random lifts and spectral edge laws. The [Challenge](../lean/palomar/LiftEdges/Challenge.lean) specifies the finite estimates used in the argument. The [proof routes](paper_routes.tsv) list dependencies.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `margin` | Lower bound for the diagonal margin at internal degree at most two. |
| Lemma 2 | `update` | Finite rank resolvent update over complex matrices. |
| Lemma 3 | `projector` | Point mass estimate from the Poisson integral of a discrete measure. |
| Lemma 4 | `span` | Coordinate bound for a unit combination of columns. |
| Theorem 5 | `motion` | Displacement under an entrywise perturbation using max-min certificates. |
| Lemma 6 | `residual` | Squared likelihood error in terms of moments. |
| Theorem 7 | `tilt` | Estimate a tilted observable using a likelihood approximation. |
| Theorem 8 | `planting` | Change of a test integral under a coupling with prescribed marginals. |
| Lemma 9 | `square` | Complete the square with a response satisfying the interior equations. |
| Theorem 10 | `elimination` | Equivalence of full and reduced positivity. |
| Lemma 11 | `threshold` | Linear inequality at a least upper bound. |

## Hypotheses

The resolvent identity uses a right inverse of the initial matrix and a right inverse of the reduced update matrix. The projector estimate assumes a bound for a finite weighted sum. Its use with the imaginary part of a resolvent is a spectral theorem calculation.

The max-min certificate records an attaining orthonormal frame with a coordinate bound and a test vector in every frame. The variational principle supplies these certificates for symmetric matrices with the required eigenvector bounds. The coupling estimate uses specified finite marginals. The elimination theorem takes an interior response satisfying the bilinear equations.

## Manuscript arguments

The pairing switch, small subgraph conditioning, limits of likelihoods, identification of the spectral law, matching couplings and graph cover applications are manuscript arguments. The comparison uses the [Huang, McKenzie and Yau preprint](https://arxiv.org/abs/2412.20263v2) for the marginal edge laws of uniform simple graphs. The one-sided question requires no independence of the two spectral edges. The optional probability for both edges relies on the joint extension outlined in their Remarks 3.10 and 3.12.

The [finite checks](../checks/lifts.py) verify forcing of loops, digons and triangles in pairings, compare the exact reweighted distributions of small pairings with independent factors, test deletion of a label and compute Schur complements for decorated covers using rational arithmetic.
