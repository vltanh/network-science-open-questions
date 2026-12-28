# Formal scope

The [manuscript](paper.pdf) proposes an unrestricted selective trace proof of the eigenvalue bound. The [Challenge](../lean/palomar/SelectiveTrace/Challenge.lean) states the formal results, and the [proof routes](paper_routes.tsv) give their dependencies.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `coverage` | Partition a finite path set by the full test. |
| Lemma 2 | `orderedPower` | Expand a power with the factors in order. |
| Theorem 3 | `joins` | Separate the full trace and the join failures. |
| Lemma 4 | `spectralMoment` | Compute an even trace by the spectral theorem. |
| Theorem 5 | `detection` | Bound an event by an even trace and a first moment. |
| Theorem 6 | `comparison` | Combine separate signed bounds over a finite space. |
| Lemma 7 | `template` | Bound the template size using marked vertices. |
| Lemma 8 | `branching` | Bound possible branching using the order. |
| Lemma 9 | `windows` | Extend a uniform window bound to all lengths. |
| Lemma 10 | `geometricTail` | Sum polynomially weighted chain extensions. |
| Lemma 11 | `initial` | Check the polynomial at lengths one and two. |
| Lemma 12 | `recurrence` | Check the recurrence of the characteristic powers. |
| Lemma 13 | `shiftPower` | Apply the difference to one power. |
| Theorem 14 | `shiftWave` | Evaluate the shifted expression in both roots. |
| Lemma 15 | `separation` | Give a lower bound when one term dominates. |

## Interpretation

The block matrices are real and the sampled index type is finite. A product uses the order of the positions. Its trace must equal the size of the specified set of paths with each block accepted, and paths passing the full test must form a subset. Under these hypotheses the signed trace identity follows from finite sums. The finite comparison theorem works on unnormalized counting measure. It assumes symmetry of the weighted matrix, detection of a large eigenvalue up to a nonnegative error, and bounds on the signed sums and total error. The even trace calculation uses Mathlib’s spectral theorem for Hermitian matrices over the reals.

The template and degree estimates are numerical consequences of the degree inequalities. The window estimate assumes a bound up to the first window and a recurrence for longer lengths. The repeated traversal estimate is summability of a polynomial times a geometric sequence. The characteristic powers are indexed from zero for walks of length one. The quotient in the formulas is used for distinct real roots.

## Manuscript proofs

The graph model and interpretation of the finite sets, exposure of arrows, template reconstruction, pruning, uniform resolvent estimate, meromorphic generating functions, multivariate coefficient bound, level sets for the auxiliary spectral gap, choice of parameters, degree-two case and probabilistic conclusions are outside the Lean statements. In particular the hypotheses of the comparison theorem for random permutation graphs are established in the manuscript. The formalization does not certify the main result as a whole.

The [exact checks](../checks/verify.py) enumerate small permutation tuples and folded paths. They compare products with the walks counted by the full test and the join failures, check the falling factorial weights and shifted moments, and vary a long loop on a fixed template. A short graph is subcritical exactly when $(qI-H^2)x=\boldsymbol 1$ has a positive solution for its nonbacktracking matrix $H$. Indeed the convergent inverse series gives one below threshold, and such a solution implies $H^2x<qx$, forcing spectral radius below $q$ for $H^2$ by positive diagonal scaling. This test uses rational arithmetic.

## Context and further questions

Friedman’s Theorem 8.1 gives the selective trace expansion. Bordenave and Collins use high moments of matrices counting paths with at most one cycle. Chen, Garza-Vargas, Tropp and van Handel give stronger spectral tails with polynomial traces. The proposal here concerns the separate expansion for the corrections at the joins and the comparison using the local window test. Priority and expert review remain open. A sharper first moment estimate or a different comparison at the length of a single block could help recover the optimal probability exponent by selective traces.
