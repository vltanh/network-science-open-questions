# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/PathComparison) · [Challenge](../lean/palomar/PathComparison/Challenge.lean) · [Solution](../lean/palomar/PathComparison/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Data

A demand has a weight, a predicate for each directed arc it traverses, and a finite set of underlying edges. Each underlying edge occurs at most once per demand. Rows are arcs and columns are underlying edges. The formal identities allow any such incidence data. They do not require connectivity or a probability normalization.

For a fixed path table let $C_{if}$ be the total mass of demands using arc $i$ and underlying edge $f$. The row sum $d_i$ counts demands with their lengths as multipliers. In a reversible chain the two orientations of $f$ have the same conductance. The denominator for column $f$ is $D_f=\max_{[i]=f}d_i$, including either direction even when the two loads differ.

## Correspondence

The [audit](../lean/scripts/Audit.lean) checks the library and Solution. The comparator checks declarations in the PathComparisonChallenge namespace.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `loads` | Expand the directed load as a sum over the underlying edge columns. |
| Theorem 2 | `comparison` | Normalize the constants and give strict comparison tests in both directions. |
| Lemma 3 | `realize` | Choose positive conductances below any prescribed positive cap for a given profile. |
| Theorem 4 | `upperBound` | Determine the greatest ratio over positive profiles of maximum one. |
| Theorem 5 | `lowerBound` | Determine the infimum and characterize attainment by a support condition. |
| Lemma 6 | `strictColumn` | Bound a normalized column given the directional loads and the restrictions on equality. |
| Lemma 7 | `pairedMin` | Compute the column maximum under diagonal domination. |
| Theorem 8 | `regular` | Characterize universal dominance for a symmetric nonnegative matrix with positive row sums. |
| Lemma 9 | `sparseRow` | Bound the sum of a row using the size of its off-diagonal support. |
| Lemma 10 | `denseRow` | Combine a bound on exceptional entries with a bound on all remaining entries. |

## Verification boundary

Theorem 2 applies to every positive resistance vector with positive normalization weights. Theorems 4 and 5 concern the set of positive profiles of maximum one. Lemma 3 scales conductances on the used edges. The manuscript derives the interpretation of this set for chains with freely varying holding probabilities and paths omitting holding steps.

Lemma 6 takes the compatibility conditions on arc directions as hypotheses. The argument giving them from the heaviest demand of length at least two is in the manuscript. Theorem 8 works directly with symmetric matrix data. Its use for paired routes assumes no path uses a loop.

The consistency argument, shortest-path construction, counting of exceptional edges, tournament and trail constructions, limiting examples and the application of the spectral inequalities are manuscript arguments. The [rational checks](../checks/ratios.py) calculate loads independently from the routes, verify profile identities and test examples at finite sizes.

## Sources

[Diaconis and Stroock, pp. 37–38 and Remark 2.3 on p. 47](https://doi.org/10.1214/aoap/1177005980) specify the path conventions and the comparison problem. [Sinclair, Theorem 5 and pp. 7–8](https://people.eecs.berkeley.edu/~sinclair/flow.pdf) gives the upper bound on $K/\kappa$ in terms of the longest path. [Kahale, DIMACS 95-41, Section 2](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/abstracts/1995/95-41.html) optimizes general length functions by a spectral argument. Its incidence product uses directed columns. The manuscript combines opposite columns for reversible conductances.
