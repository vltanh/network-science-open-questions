# Formal statements and proof coverage

[Manuscript](paper.pdf) · [Definitions](../lean/BalancedBlocks/Defs.lean) · [Challenge](../lean/palomar/BalancedBlocks/Challenge.lean) · [Solution](../lean/palomar/BalancedBlocks/Solution.lean) · [Metadata](../lean/palomar/BalancedBlocks/formalization.yaml)

## Interpretation

[Göbel and Jagers](https://doi.org/10.1016/0304-4149(74)90001-5) define their graphs in §1.2, the walk in §1.3 and balance in Definition 3.3. Theorem 3.7 treats cut vertices. Their proposed classification in §3.6 fails on the block in the note on p. 336. The draft gives a different characterization. The connected networks include simple blocks without a lower bound on vertex degree. Under the convention that $K_2$ is a block it belongs to the zero rank case.

A `Net V E` names the endpoints of each indexed undirected edge in either order. Parallel edges are distinct elements of `E`. The neighbour sum visits both ends of a loop. Choosing an incident end uniformly specializes to uniform choice of a neighbour in a simple graph. `Net.Connected` tests whether potentials constant across all edges are constant everywhere. On a connected graph follow a path to propagate the equality. On a disconnected graph use a component indicator. The circulation test `Net.cycles` is the dual equation against every potential. Taking the indicators of single vertices recovers the local equations and taking their linear combinations gives the converse.

The recursion `Net.stopped t n x` starts at zero and assigns zero at the target. Elsewhere it adds one to the average over the remaining horizon. Conditioning on the first step identifies this with the mean of the minimum of the hitting time and $n$. Monotone convergence gives its supremum `Net.hit` as the expected hitting time. Lean proves convergence and finiteness of the recursion, solves its equations and derives the commute formula for `Net.commute`. The conditioning and expectation interpretation are in the manuscript.

## Comparison targets

The exported declarations are in `BalancedBlocksChallenge`. They use the same definitions on both sides of the comparison.

| Manuscript | Declaration | Argument |
| --- | --- | --- |
| Theorem 1 | `shape_unique` | A positive weighted sum of squared response differences vanishes. Isolators recover each weight. |
| Lemma 2 | `size_bound` | A class weight vector embeds in the space of bilinear forms on the template. |
| Lemma 3 | `finite_menu` | A subset of the ternary cube determines a span. Projecting a template and its shape to the span is injective. |
| Lemma 4 | `rank_formula` | Gradients and their transpose have equal rank. Connectedness identifies the gradient kernel with the constants. |
| Lemma 5 | `hit_limit` | An injective grounded Laplacian supplies a nonnegative upper bound for the increasing stopped means. |
| Theorem 6 | `walk_projection` | Subtract gradients of hitting times and test against vertex potentials to construct the circulation response. |
| Lemma 7 | `isolation` | Allowed trails give aligned signed flows and a second flow avoiding common directions outside the class. Splitting their sum gives isolators. |
| Lemma 8 | `compression` | Use one coordinate for each signature and lift using the signs in signed circulations. The restricted vectors span a template. |
| Theorem 9 | `generation` | The rank condition makes the lift onto. Reproduction transfers to the compressed space weighted by the class counts. |
| Theorem 10 | `classification` | A common nonzero diagonal activates all edges. Compression and the shape criterion give both directions. |
| Theorem 11 | `wheel_obstruction` | Rotation forces a common rim weight and a common spoke weight. A rational ratio gives a recurrence with an impossible least denominator. |

## Boundaries

The template equations and integer class counts characterize balanced graphs independently of a search algorithm. In `classification` the colour type is `Fin k` with $k\le g^2$. The separate finiteness theorem applies on every such type. A template need not have a shape, need not admit integral proportions, and need not have a drawing. The manuscript supplies the real algebraic algorithm for determining allowable integer rays. Its illustrations include the inverse Gram calculation, degree-two suppression, the small-core list and the map from subdivided wheels to wheel drawings. The latter uses the difference of consecutive rim flows at the spoke. The Lean theorem quantifies over every drawing satisfying this explicit pattern. The graph operations and the examples are outside the numbered statements.

The isolation proof chooses both flows. A Hamilton cycle of $K_4$ shows why fixing the first cycle, as in the formulation of [Caporaso and Viviani, arXiv version, Lemma 3.3.1](https://arxiv.org/pdf/0901.1389v3#page=15), would be too restrictive. The proof in [Isolation](../lean/BalancedBlocks/Isolation.lean) uses a cut argument and does not assume that formulation.

## Verification

[Audit.lean](../lean/scripts/Audit.lean) traces dependencies through the library and Solution. The [proof routes](paper_routes.tsv) record citations among the numbered results in the manuscript. The comparator permits `propext`, `Classical.choice` and `Quot.sound`. The [replay script](../checks/replay.py) compares the exports under Lean, Nanoda and verified Con-Ron. The statement placeholders are confined to Challenge. Its finite vertex parameter for `isolation` is preserved in Solution. A linter reports it as unused because the library proof requires finiteness only of the edge set.

The [exact checks](../checks/balance.py) build connected simple graphs through order seven by adjoining a vertex with a nonempty neighbour set and comparing isomorphism types. They solve the first-step equations, enumerate spanning trees, test common supports and compute compressed responses. These tests and the manual interpretation of previous results are independent of kernel verification.
