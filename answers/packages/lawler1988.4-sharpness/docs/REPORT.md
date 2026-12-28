# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/FiniteCheeger) · [Challenge](../lean/palomar/FiniteCheeger/Challenge.lean) · [Solution](../lean/palomar/FiniteCheeger/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Model

The [definitions](../lean/FiniteCheeger/Defs.lean) use real masses and rates. A `Network` has an index set for undirected edges with nonnegative conductances and a positive mass at each vertex. The `loss` is the killing rate times the mass. A `budget` with coefficient $\beta$ is the rate inequality integrated against every nonnegative function. Testing singletons gives the pointwise version. The predicate `expands` tests indicator functions including the constant one. The full-state choice matters for killing.

For a path of sites $0,\ldots,N$, the index $N$ labels the edge going to the boundary. Functions are written on natural numbers and the sums use only the indicated sites. The mass at site zero is `first r`, and `scale r i` gives the mass for $i>0$. A pair of paths with a common central vertex uses `total`. The theorem `transfer` compares all nonnegative lower bounds, expressed without divisions by possibly zero norms. The theorem `twinCut` considers the two possible center indicators, and includes equality for one entire path.

## Correspondence

The comparator uses `FiniteCheegerChallenge`. The [audit](../lean/scripts/Audit.lean) checks the library and Solution. The declarations below belong to `FiniteCheeger`.

| Manuscript | Declaration | Argument |
| --- | --- | --- |
| Lemma 1 | `coarea` | Extend the cut inequality by removing successive positive levels |
| Lemma 2 | `edgeBound` | Complete the square on a single edge |
| Theorem 3 | `tangent` | Charge the killing and edge terms under a general rate budget |
| Theorem 4 | `envelope` | Use the curved or linear supporting line for the half coefficient |
| Theorem 5 | `fullBudget` | Use the curved supporting line for the full rate |
| Theorem 6 | `pairEquality` | Expand the cut inequality and squared residual of the two-state example |
| Lemma 7 | `pathRates` | Compute the incident rates and divergence |
| Theorem 8 | `pathCut` | Telescope signed differences and test the full set |
| Theorem 9 | `twinCut` | Control both sides of a cut through the central vertex |
| Theorem 10 | `transfer` | Equate the nonnegative Rayleigh lower bounds of the two models |
| Theorem 11 | `pathTrial` | Sum a geometric trial and estimate its finite length error |
| Theorem 12 | `twinTrial` | Use opposite geometric functions and zero at the center |
| Theorem 13 | `prescribed` | Parametrize the trial by a prescribed conductance |
| Theorem 14 | `shifted` | Interpolate the path with uniform killing |
| Theorem 15 | `quadratic` | Bound the relative excess for length parameter k to the fourth |
| Lemma 16 | `projection` | Sum squared distances from orthogonal projections |
| Lemma 17 | `assemble` | Combine the cut estimates under a volume constraint |
| Lemma 18 | `hubParameters` | Verify central degree and expansion inequalities |
| Lemma 19 | `realization` | Compute the common factor in layer volumes and normalized flows |

The finite variational and cut estimates do not require an eigensolver. The manuscript identifies their spectral meanings, passes from a gap to a killed form using an eigenfunction and describes finite equality and the infima over all finite systems. The full-budget endpoint $h=1$ uses the cut of the whole space in the manuscript. The affine plane, the layer construction, the interpretation of oriented counts and the existence of the regular graphs are manuscript arguments. The formal arithmetic of the layer normalization distinguishes the initial mass from the geometric sequence.

## Verification

The Challenge contains proof placeholders. The library and Solution use only the standard Lean axioms. [Replay](../checks/replay.py) checks exports with Lean, Nanoda and verified Con-Ron. [Exact arithmetic checks](../checks/cheeger.py) enumerate cut ratios, eliminate the central value using the mean-zero constraint, verify positive pivots for the energy minus the predicted lower bound times squared norm, and compare the trial quotient. The graph checks exhaust subsets of a small affine plane and test degree, scaling and capacity identities for larger symbolic instances. They avoid constructing the large regular graphs in memory.
