# Formal statements and scope

[Manuscript](paper.pdf) · [Definitions](../lean/StrongCubic/Defs.lean) · [Challenge](../lean/palomar/StrongCubic/Challenge.lean) · [Solution](../lean/palomar/StrongCubic/Solution.lean)

## Pairings and sources

The label set `V` is any finite subset of $\mathbb N\times\{0,1\}$. Its Boolean tag prescribes a split at false or a merge at true. Every pair of disjoint finite label sets can be encoded this way. Labels need no canonical order. A vertex has a first incoming slot and a first outgoing slot. Its second slot is outgoing at a split and incoming at a merge. In `Pairing V` an injection from heads to tails sends each head to the tail of its entering arc. This allows loops, parallel arcs and unused tails.

The predicate `Closed f U` requires each arc ending in $U$ to start there. A `Source` is a minimal nonempty closed set. For each nonempty graph, a vertex set consisting of the predecessors of one vertex, including that vertex, is nonempty and closed. Conversely, every nonempty closed set contains all predecessors of each of its members. Thus `Source (Closed f) V` expresses strong connectivity on nonempty labels. Section 3 gives the interpretation of the minimal closed subsets as source components.

The terms in `atoms (Closed f) U` are sources for the ambient pairing contained in $U$. The signed weight `charge` is zero unless these sets cover $U$. On a cover it is $(-1)$ raised to the number of sources. The sums `signed` and `strong` use all pairings. Their respective values on the empty label set are one and zero.

## Correspondence

Names lie in `StrongCubic`, with comparison statements in `StrongCubicChallenge`. The [dependencies](paper_routes.tsv) use the manuscript labels.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `cancellation` | Summing the signed weights of all subsets gives zero for every pairing on nonempty labels. |
| Lemma 2 | `marked` | The sign reverses on removal of the source containing a marked vertex. |
| Lemma 3 | `extendSum` | Fixing a pairing on a closed subset leaves a free injection of the remaining heads. |
| Lemma 4 | `blockSum` | The weighted contribution of a fixed source factors into the strong count and the signed complementary count. |
| Proposition 5 | `sourceRow` | The sum over labelled subsets of the signed count times the extension factor vanishes on nonempty labels. |
| Proposition 6 | `blockRow` | Marking a vertex gives the labelled subset convolution for the strong count. |
| Lemma 7 | `groupLabels` | A sum over subsets groups by split and merge counts with a product of binomial coefficients. |
| Theorem 8 | `signedCounts` | The first triangular table computes the total signed weight on every finite label set. |
| Theorem 9 | `strongCounts` | The second triangular table counts strong pairings, excluding the empty graph. |
| Corollary 10 | `cubic` | On equal type counts the output counts strong bijections of slots. |
| Theorem 11 | `diagonal` | The marked convolution on the diagonal involves only balanced pairs of type counts. |

In `extCount` natural subtraction takes a nonnegative part. If $2a+b<u+2v$ then $u<v$ and the internal pairing count is zero. The recursions `signedStep` and `strongStep` take a depth parameter. The evaluations `table a b` and `count a b` use depth $a+b+1$. Each proper term decreases total size. The proof of `strong_iter` identifies the numerator divided in equation (6) with an integer multiple of $a+b$ before applying integer division.

## Scope of verification

The formal equations use integer counts. [Section 2](paper.pdf#page=2) suppresses vertices of type $(1,1)$ and converts a labelled cubic count to $s_{r0}$ by dividing by $4^r(r!)^2$. The equivalence of the source definition with path reachability, this generating function argument and the normalization are manuscript arguments. [Section 5](paper.pdf#page=5) derives the insertion identity and the quadratic algorithm in the manuscript. The [arithmetic checks](../checks/verify.py) compare them to the integer recurrences and to the bivariate coefficient extraction of [Dovgal and coauthors](https://arxiv.org/abs/2009.12127).

The proposed recurrence concerns the leading coefficient. It uses the pole limit and is independent of the full shape of [equation (29.17)](https://arxiv.org/abs/math/9310236).
