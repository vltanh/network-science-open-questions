# Formal scope

The [manuscript](paper.pdf) gives the trace expansion for independent uniform permutations. The [Challenge](../lean/palomar/TraceBases/Challenge.lean) and [proof routes](paper_routes.tsv) describe the formal statements and their dependencies.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `threshold` | Compute the first possible exterior rank and the square case. |
| Lemma 2 | `reality` | Exclude nonreal outer roots of the vertex quadratic. |
| Lemma 3 | `compactification` | Pass to a determinant zero when some chain lengths diverge. |
| Lemma 4 | `geometricTail` | Control the length sums for repeated chains. |
| Lemma 5 | `chebyshev` | Split the two roots of the reduced polynomial series. |
| Lemma 6 | `errorSeries` | Continue the series of a polynomially bounded exponential error. |
| Lemma 7 | `termSeries` | Sum a rising binomial times a geometric progression. |
| Lemma 8 | `clearing` | Clear denominators on a common connected continuation set. |
| Theorem 9 | `finitePoles` | A finite expansion admits only finitely many reciprocal poles. |
| Lemma 10 | `exclude` | Remove a set having a right gap from an approaching family. |
| Lemma 11 | `cascade` | Propagate fresh bases through the rank filtration. |
| Theorem 12 | `obstruction` | Exclude finite expansions under the accumulation and pole hypotheses. |
| Lemma 13 | `blocks` | Sum the dyadic bounds for grouped terms. |

## Hypotheses

A finite expansion uses the rising binomial basis for polynomial factors. The predicate Fits includes an error bounded by a fixed power of $k+1$ times $s^k$. Poles asks for a common connected continuation set containing zero and nonzero limits after multiplication by $1-xz$ along sequences approaching $1/x$. It does not assume a meromorphic continuation across accumulation points.

For Theorem 12 take $B_j$ to be the exterior roots up to rank $j$ and $S_j$ the positive Perron radii at rank $j$ of folded cores with an available outgoing label. The fresh set is $S_j\setminus B_{j-1}$. The theorem assumes a nonempty initial set and a right gap in $B_j$ with approach from above in $S_{j+1}$ at every fresh point. At the tested rank it assumes pole limits on all fresh points. The theorem applies above the initial rank, and at that rank if its fresh set is infinite.

The graph interpretation, compression identity, enumeration of walks, establishment of these hypotheses for the trace, distribution arguments, absolute summation obstruction and grouped representation are manuscript arguments. The Lean results include the determinant limit and the conditional obstruction. The main graph theorem has no end-to-end formal proof.

## Independent finite checks

The [program](../checks/bases.py) explores trajectories by canonical vertex names, allowing loops and repeated edges. It compares the resulting rational weights with direct permutation averages through size four and word length six. It extracts coefficients at inverse size zero for ordinary and cyclic words, tests conjugation by prefixes and checks the divisor count at degree two.

The program enumerates folded labels and unlabelled automorphisms for the degree-four exterior cores in Section 5. It uses exact integer determinants on unsubdivided and subdivided turn matrices. For branching factor nine it tests the connecting path from the critical bouquet to a new loop.

## Prior work

[Friedman's memoir](https://arxiv.org/abs/cs/0405020) gives the question and error scale. [Friedman and Kohler](https://arxiv.org/abs/1911.05705) give type-specific growth allowances. [Chen, Garza-Vargas, Tropp and van Handel](https://doi.org/10.4007/annals.2026.203.2.4) supply the polynomial estimates used for smooth traces. [Parraud's preprint](https://arxiv.org/abs/2612.40313) contains closely related support containment for permutation polynomials. The manuscript derives continuation directly and evaluates the singular parts at new exterior roots. Priority for the finite criterion, masses and grouped expansion remains open to review.
