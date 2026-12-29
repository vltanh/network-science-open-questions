# Lean formalization

[Paper](paper.pdf) · [Challenge](../lean/palomar/DisjointDensity/Challenge.lean) · [Solution](../lean/palomar/DisjointDensity/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The table gives the theorem names in `DisjointDensity`. The comparator checks the same names in `DisjointDensityChallenge` against a separate statement file containing the shared definitions. Each arc relation lives on a finite type. `edges` counts ordered pairs, so a symmetric edge crossing a cut contributes once from its first side to its second.

## Results in the introduction

| Result | Proof | Lean declarations and scope |
| --- | --- | --- |
| Main theorem, exact complexity | Section 2 | `squared` and `fixedDegree` give the integer certificate and the reduction. The paper gives the complexity conclusions and the algorithm for paths and cycles. |
| Theorem A, additive error | Section 3 | `scaling` gives the duplication identity used to enlarge the score difference. |
| Theorem B, fixed degree | Section 4 | `graphGap` gives the score and spectral bounds under the hypotheses on the kernels. The paper supplies the hardness inputs. |
| Theorem C, shared vertices | Section 5 | `overlap`, `enlarge`, `coreBound` and `portCut` control the scores under the overlap constraints. |
| Theorem D, approximation algorithm | Section 6 | `arcScore`, `certificate` and `conditional` supply inequalities for rounding and deterministic selection. The relaxation and the running time are treated in the paper. |

## Exact decision problems

`AtLeast G p q` asks for disjoint nonempty $S,T$ with $p^2|S||T|\le q^2 e_G(S,T)^2$. For $q>0$ this tests the rational threshold $p/q$. The switched construction uses the predicate `Meets M B` for score at least $M-2B/M$. Its copy type uses `none` for the special port index. In the uniform duplication result, `Upper` clears the denominator on every disjoint pair, including empty sides. The optimum is the least nonnegative upper bound.

For `fixedDegree` the input is any simple symmetric finite graph, a prescribed missing degree $k\ge3$ and a cut budget $b$ within the square of the order. The output is a graph with order, degree, connected bipartite complement and the integer threshold equivalence. `RowData` records the local row cut lower bound, adjacency between rows of each block, uniqueness of an external port per row and the cut formula for whole blocks. `rowConstruction` supplies these data using a finite injection of the vertices into the row indices. The equality clause in `rowRound` identifies the sides when the budget is minimal.

## Approximation

A symmetric nonnegative kernel with unit row sums represents a stochastic matrix. `Near` bounds differences of bilinear forms on arbitrary real vectors in Euclidean norm. `SpectralBound` tests real quadratic forms on the subspace of zero sum. `Sandwich` states the disjoint upper bound and the lower bisection witness. The transfer uses an involution on darts, the map from darts to vertices, and explicit maximum cut data. `graphGap` assumes approximating kernels of the specified accuracy, support and integrality. The paper selects such kernels using [Alon's expander construction](https://doi.org/10.1007/s00493-020-4429-x).

The hyperplane estimates begin with the real correlation inequality and the finite sums of the midpoint rule. For the mixture, the [fraction calculation](../checks/rounding.py) uses the exact breakpoints. The [Lean certificate](../lean/DisjointDensity/Certificate.lean) bounds the same piecewise functions from below on rational intervals, rounds coefficients down and tests the resulting quadratics in the kernel. The deterministic choice lemmas assume bounds on the conditional means and their numerical errors.

## Scope

Complexity classes, the construction times, the path and cycle dynamic program and the reductions from published hardness gaps are treated in the paper. The parity gadget has a finite verified truth table. The hardness implication below $0.926$ additionally uses a preprint and is separate from the bound using published inputs. The overlap proofs use finite clique and block estimates. The complexity deductions and amplification of those instances use the text. The optimization oracle, Gram construction, Gaussian probabilities, discretization and numerical complexity of the rounding algorithm are paper arguments.

## Statements

| Result | Lean | Content |
| --- | --- | --- |
| Lemma 1 | `regular` | Replacing two matched edges by internal edges at active ports preserves symmetry, simplicity and degree. |
| Lemma 2 | `deficit` | A near-maximum score forces coverage and bounds the missing pairs and imbalance. |
| Lemma 3 | `blocks` | A partition with sufficiently few missing arcs consists of whole blocks. |
| Lemma 4 | `cost` | Each original arc across a bisection accounts for two missing arcs between whole blocks. |
| Theorem 5 | `reduction` | Threshold feasibility in the switched graph is equivalent to a bisection within budget. |
| Lemma 6 | `squared` | Nonnegative rational thresholds have an equivalent integer certificate. |
| Theorem 7 | `maxCut` | From a simple input the padded complement and switches give the regular output, order, degree and equivalence to the Simple Max Cut decision. |
| Lemma 8 | `cliqueLoss` | A disjoint pair in the complement of matched dart cliques yields a bisection within half a unit of the scaled deficit. |
| Theorem 9 | `cliqueThreshold` | The dart construction preserves the integer budget and fixes the complement degree. |
| Theorem 10 | `subcubic` | The direct complement test holds for a connected graph of maximum degree at most three. |
| Lemma 11 | `rowConstruction` | The explicit row cycles, offsets, sockets and external matching realize a regular bipartite graph, connected for connected input. |
| Lemma 12 | `rowRound` | A feasible disjoint pair gives a bisection. At equality with the budget the sides are whole blocks. |
| Theorem 13 | `rowGap` | Row data and regular bipartiteness give the exact integer test and the degree of the output. |
| Theorem 14 | `fixedDegree` | The reduction from Simple Max Cut yields a connected bipartite regular complement of any prescribed degree at least three. |
| Lemma 15 | `sampleCounts` | Summing over copy selections counts vertices and loopless arcs with the stated multiplicities. |
| Theorem 16 | `scaling` | Every nonnegative upper bound on disjoint density scales exactly under uniform duplication. |
| Lemma 17 | `roundCut` | Rounding separate coordinates of a fractional cut preserves a lower bound on its value. |
| Lemma 18 | `completion` | An unbiased completion earns at least a quarter of the omitted mass in addition to the partial cut. |
| Lemma 19 | `coefficient` | Solving the matching coefficient inequality gives the stated radical. |
| Lemma 20 | `calibration` | The factorization controls loss from imbalance and omitted vertices. |
| Theorem 21 | `transfer` | A cut upper bound implies a disjoint rectangular bound after adding the uniform weight and matching. |
| Lemma 22 | `attainment` | A balanced maximizing cut crossing the entire matching attains the calibrated value. |
| Lemma 23 | `triangle` | An explicit ratio of side sizes violates the scalar bound below the critical matching weight. |
| Theorem 24 | `dartProfile` | A loopless multigraph in dart coordinates has a balanced witness in opposite sheets and the required cut upper bound. |
| Lemma 25 | `robust` | A bound for bilinear forms bounds every rectangular sum at its geometric scale. |
| Lemma 26 | `replacement` | The product and global replacement incur at most three times the operator error. |
| Lemma 27 | `incidence` | Each shifted incidence matrix has constant row sum and the square-root discrepancy bound. |
| Lemma 28 | `simplicity` | Disjoint labels give a simple symmetric regular graph. |
| Theorem 29 | `fiberError` | Block incidence errors combine into a bound on the whole bilinear form. |
| Lemma 30 | `inflation` | Averaging on independent fibers preserves the error bound. |
| Lemma 31 | `blockCut` | The inflated loopless matrix inherits the original bound on cut fraction. |
| Theorem 32 | `transferGap` | The realization supplies an upper bound for every disjoint pair, a balanced lower witness and spectral control. |
| Theorem 33 | `graphGap` | The simple regular realization follows from dart, mixing and integrality data. |
| Lemma 34 | `parity` | Optimization over the local bits yields the exact cut counts for either parity. |
| Lemma 35 | `ratios` | The radical expression and rational comparisons for hardness and expansion hold. |
| Lemma 36 | `mixBound` | Centering the indicators bounds the weight of an arbitrary rectangle. |
| Theorem 37 | `overlap` | Splitting cases by side-size product bounds the score with a small permitted intersection. |
| Lemma 38 | `enlarge` | Enlarging one side of a bisection realizes a prescribed intersection and controls the denominator. |
| Lemma 39 | `coreLift` | Adding a disjoint clique to both roles realizes the induced score. |
| Theorem 40 | `coreBound` | A large common clique permits extraction of a fixed-size induced set from a large intersection. |
| Lemma 41 | `capDeficit` | Near the capped score bound the omitted mass, number of missing pairs and imbalance are small. |
| Theorem 42 | `portCut` | Given block counts and the marked-rectangle lower bounds on missing pairs, majority rounding recovers a feasible bisection. |
| Lemma 43 | `angle` | The arcsine estimate applies under the two scalar lower bounds on the correlation. |
| Lemma 44 | `oneLevel` | The signed correlation constraint implies a lower bound at one eligible level. |
| Lemma 45 | `curve` | The piecewise profile equals the positive-part formula. |
| Theorem 46 | `arcScore` | The mean arc gain over levels satisfies the profile bound under the stated moment identities and correlation inequalities. |
| Lemma 47 | `certificate` | The exact reciprocal mixture is at least 51001/100000 for every diagonal ratio of at least one. |
| Lemma 48 | `penalty` | Positive potential implies the required density inequality by arithmetic and geometric means. |
| Lemma 49 | `trial` | A finite distribution satisfying the gain, cost and error bounds contains a positive realized trial. |
| Lemma 50 | `conditional` | Maximizing approximate conditional values loses at most the averaging error plus twice the evaluation error. |
