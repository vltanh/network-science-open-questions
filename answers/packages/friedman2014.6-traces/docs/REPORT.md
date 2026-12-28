# Formal scope

The [manuscript](paper.pdf) gives the graph and matrix results. The [Challenge](../lean/palomar/DirectTraces/Challenge.lean) specifies the Lean statements and the [proof routes](paper_routes.tsv) give the dependencies between numbered results.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `idealWeight` | Evaluate the ideal Lagrange weights by factorials. |
| Lemma 2 | `attenuation` | Bound the ideal weights by a Gaussian profile. |
| Lemma 3 | `spacing` | Control the parity samples and the gaps between them. |
| Lemma 4 | `rounded` | Bound the rounded weights by two. |
| Lemma 5 | `total` | Sum the integer denominators. |
| Proposition 6 | `grid` | Verify the admissibility hypotheses for the parity samples. |
| Lemma 7 | `basisBound` | Bound the sum of absolute Lagrange basis values on the disk. |
| Theorem 8 | `cubic` | Control a complex polynomial from one parity of reciprocal samples. |
| Corollary 9 | `rational` | Bound a rational quotient with product denominator. |
| Theorem 10 | `series` | Bound all Taylor coefficients and the remainder on the inner disk. |
| Lemma 11 | `geometric` | Sum the dyadic error majorant. |
| Lemma 12 | `cycle` | Exclude fixed half-edges from the leading reduced cycle. |
| Lemma 13 | `paired` | Bound paired segment sums by squared norms. |
| Lemma 14 | `detection` | Control the event from normalized tests with a common approximation. |
| Corollary 15 | `probability` | Pass from inverse sheet count to convergence to zero. |

## Interpretation

The interpolation theorem uses every reciprocal integer of one parity from $32d$ onwards, and zero. For $d=0$ the polynomial is constant, so a reciprocal at the natural index zero in Lean adds no condition. The series theorem requires $d>0$ and a sum of moduli of the denominator coefficients at most $36d^3$. It provides complex coefficients, estimates at every order and a uniform Taylor remainder for $72d^3|z|\le1/2$. Its proof uses the derivative estimate and Taylor expansion in Mathlib.

The cycle statement treats the integer inequalities for a pattern on $v$ vertices with $e$ ordinary constraints and $f$ fixed involution constraints. The paired estimate treats the segment sums after fixing the cutting times and offsets. The detection statement bounds the mass of an event under nonnegative weights. It requires the normalized traces to be ordered, to have a gap of at least $1/(Dn)$ on the event and to have weighted sums within $Ck^6/n^2$ of a common value.

The probabilistic identification of rational functions, logarithmic generator dependence, smooth approximation, group coefficient count, splitting of positive convolution paths, operator norm estimates, distributional support and parity averaging are manuscript arguments. The Lean project does not establish the hypotheses of the detection statement for random covers. The spectral confinement result and the all-order graph expansion have no end-to-end formal proof.

## Checks and attribution

The [finite checks](../checks/verify.py) evaluate the ideal and rounded interpolation weights, disk bounds and a Chebyshev example. They compare equality patterns with exact averages over permutations and matching labels, check the first coefficients against cyclic reduction and test transitions between matchings on consecutive sheet counts. They compute adjacency traces on a disconnected base with a bridge, a whole loop, a half-loop and an isolate.

[Zhandry, Theorem B.1](https://eprint.iacr.org/2012/182) gives the cubic method for real polynomial samples. [Chen, Garza-Vargas, Tropp and van Handel](https://doi.org/10.4007/annals.2026.203.2.4) give the rational trace and smooth test approach for permutations. [Bordenave and Collins](https://doi.org/10.4007/annals.2019.190.3.3) establish spectral convergence by weighted nonbacktracking operators. Priority for the quantitative bound and the modified trace argument remains open to review.
