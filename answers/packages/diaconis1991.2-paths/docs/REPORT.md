# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/SubsetPaths) · [Challenge](../lean/palomar/SubsetPaths/Challenge.lean) · [Solution](../lean/palomar/SubsetPaths/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Paths and tests

A candidate path is a finite set of directed arcs, with no repetition. The bounds only need these sets. The ground set of columns for rounding can include distinct candidates with the same arc set. Each column belongs to exactly one demand.

The local comparison uses arrays indexed by an arbitrary type. A basic observable reads a fixed finite set of coordinates and has absolute value at most one. Its cost is one. Costs add under addition and scale by the absolute coefficient under scalar multiplication. The predicate for mixing requires an expectation bound on every basic observable up to the stated width. A general function on a fixed set of marked color slots is a sum of pattern indicators. The number of patterns enters the manuscript estimate.

## Correspondence

The [audit](../lean/scripts/Audit.lean) checks the library and Solution. The comparator uses the following declarations in the SubsetPathsChallenge namespace.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `floorBound` | Average the weighted arc loads to obtain a mean square lower bound. |
| Lemma 2 | `moments` | Compute the first and second moments of the Johnson shells. |
| Theorem 3 | `rounding` | Select one column per block with row increases bounded by the largest column sum. |
| Theorem 4 | `roundedPaths` | Choose paths with load at most fractional load plus squared maximum length. |
| Lemma 5 | `orientations` | Evaluate the orientation tally under a switching recursion. |
| Lemma 6 | `orbit` | Convert a square norm contraction on a finite orbit to a pointwise estimate. |
| Lemma 7 | `product` | Bound the cost and width of a product of local tests. |
| Lemma 8 | `transfer` | Extend a basic local mixing estimate to linear combinations. |
| Theorem 9 | `comparison` | Compare expected scores using local mixing and the even moment. |
| Lemma 10 | `propagate` | Propagate an error estimate through one stage. |
| Lemma 11 | `extract` | Average over seeds via translations preserving the observed data. |
| Lemma 12 | `aggregate` | Sum central and exceptional relative errors. |
| Lemma 13 | `drift` | Identify the affine drift in the Johnson distance chain. |
| Theorem 14 | `radial` | Compute the flow across a cut with unit increments under an affine drift. |

## Scope of verification

The global rounding proof holds for arbitrary finite nonnegative real matrices with a column sum bound. The path version retains one candidate per demand, including empty paths. Constructing the fractional geodesic input from the graph and bounding bit complexity are steps in the paper.

The local argument uses the orientation identity under a switching recursion, the mixing estimate for polynomial observables and the translation identity on the good selector sets. The inverse construction, counting interpretation of the recursion, expander contraction, uniform permutation concentration, construction of the code, rank and tail estimates and running time are outside the formal claims. The paper proves them separately. The drift and cut identities hold for real data under the stated equalities. The spectral reduction uses a stabilizer average in the paper.

## Sources and checks

[Diaconis and Stroock, pp. 37–38 and 46–47](https://doi.org/10.1214/aoap/1177005980) specify directed loads and the random-path benchmark. [Sinclair, pp. 14–15](https://people.eecs.berkeley.edu/~sinclair/flow.pdf) computes the weighted fractional load. [Diaconis and Shahshahani, Stanford report p. 11](https://purl.stanford.edu/rk353tc2604) give the spherical function eigenvalues.

The [published matroid proof](https://cs.uwaterloo.ca/~lapchi/papers/submodular.pdf) starts with the feasible linear program on p. 709. Applied separately at distance $d$, the additive violation $2d-1$ for rounded integer bounds gives absolute error at most $2d$ in arc counts. [Hong, Lemma 10](https://doi.org/10.5281/zenodo.25606649) gives related upper-bound accounting for Cayley routing with multiplicities. The preprints on [weighted matroid rounding](https://arxiv.org/abs/2608.13983) and [bounded-hop routing](https://arxiv.org/abs/2610.16079) concern global choices. The latter uses a [real arithmetic discrepancy algorithm](https://arxiv.org/abs/2609.23540).

The local rule uses [Kassabov, Theorem 3](https://arxiv.org/abs/math/0505624), with background on approximate permutation uniformity in [Alon and Lovett](https://doi.org/10.4086/toc.2013.v009a015). The [finite tests](../checks/paths.py) check all balanced masks through length 14 for the schedules in the script. They enumerate initial permutations through length 8, verify conditional uniformity of marked survivors, test seed translations and concatenated code weights, and evaluate the radial identities exactly. These checks use finite schedules and small codes. They do not evaluate large symmetric group generators. The [rounding tests](../checks/table.py) use rational arithmetic to preserve heavy rows, check final arc loads and test the parity obstruction.
