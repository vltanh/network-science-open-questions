# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/TupleAgreement) · [Challenge](../lean/palomar/TupleAgreement/Challenge.lean) · [Solution](../lean/palomar/TupleAgreement/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Model

In the [definitions](../lean/TupleAgreement/Defs.lean), a partition is a label map on a finite type. The predicate `same` compares the induced equivalence relations. A `proper` partition has a nonsingleton block and an object outside it. A `Panel X m` embeds the endpoint slots and ordered anchor slots into $X$ without repetition. A `vote` scans the anchors in order and gives a rational value in $\{-1,0,1\}$. The lexicographic comparison for one partition does not depend on where the other partition first distinguishes the endpoints.

`window` specifies a conditioning event. The event for `larger` is the first active set when the counts agree. The event for `joint` is their intersection. A zero denominator gives zero in Lean. Every conditional probability assertion uses a nonempty event. The permutation sums use the full symmetric group on $X$. Uniform means with a single exceptional object sum over $X$, since that object's image is uniform. The manuscript explains the connection to uniform relative permutation.

## Correspondence

The comparator uses `TupleAgreementChallenge`. The [audit](../lean/scripts/Audit.lean) covers the library and Solution. The declarations below belong to `TupleAgreement`.

| Manuscript | Declaration | Argument |
| --- | --- | --- |
| Lemma 1 | `triple` | Identify the one-anchor comparison with the difference of binary proximities |
| Lemma 2 | `counts` | Split the product by sign and count its support |
| Theorem 3 | `conditional` | Divide the counts within each nonempty conditioning event |
| Theorem 4 | `centered` | Pair permutations exchanging the endpoint images |
| Theorem 5 | `chance` | Use the invariance of the fixed denominators |
| Lemma 6 | `singletonLaw` | Classify simultaneous decisions with one exceptional object in each partition |
| Theorem 7 | `bias` | Average over the exceptional object |
| Lemma 8 | `detects` | Place a mate first to obtain a positive comparison |
| Lemma 9 | `extremum` | Bound the squared norm of a signed difference |
| Theorem 10 | `identity` | Recover the blocks from attainable positive comparisons |
| Theorem 11 | `opposite` | Recover complementary blocks and test the anchor capacity of each |
| Theorem 12 | `kernel` | Telescope the reciprocal maximum into nonnegative Gram forms |
| Lemma 13 | `blockLaw` | Determine the joint sign for a singleton exception against one nonsingleton block |
| Theorem 14 | `blockBias` | Average the membership indicator of the exceptional object |
| Lemma 15 | `meanSupport` | Use transitivity on ordered samples for the mean joint support |
| Theorem 16 | `biasBound` | Sum the two signed inequalities over permutations admitting a joint decision |

The kernel theorem uses rational weights and a common label type. Each partition can use its blocks as labels in the power set of the object set. The Euclidean representation and resulting metric follow in the manuscript. The bound on the mean joint ratio in Lean uses the support sizes of the given partitions. The manuscript derives the sharp bound depending only on $n,k$ when $2(k-2)\ge n-1$ and characterizes when joint decisions are possible. The contingency table algorithm and its cost are manuscript arguments.

## Verification

The Challenge contains proof placeholders. The library and Solution use only the standard Lean axioms. [Replay](../checks/replay.py) checks exports with Lean, Nanoda and verified Con-Ron. [Enumeration](../checks/concordance.py) uses lexicographic comparisons of binary vectors and integer contingency counts independently. Tests range over all labelled partitions through order five, grouping the second partition by its block sizes to evaluate permutation means. Additional cases use a fixed random seed, the sign change example and the single-block family.
