# Formal statements and scope

[Manuscript](paper.pdf) · [Definitions](../lean/WalkMinima/Defs.lean) · [Challenge](../lean/palomar/WalkMinima/Challenge.lean) · [Solution](../lean/palomar/WalkMinima/Solution.lean)

## Walk counts

[Luce and Perry](https://doi.org/10.1007/BF02289146) define the symmetric relation in §2.05 and distinguish chains from chains without repetitions in §§2.06 to 2.08. Their §5.04 identifies chain counts with entries of powers. In Lean, `V` is a finite type of $N$ labeled vertices and `SimpleGraph V` supplies the symmetric, loopless relation. Mathlib’s [`SimpleGraph.adjMatrix_pow_apply_eq_card_walk`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Combinatorics/SimpleGraph/AdjMatrix.lean#L401) identifies `walks G n i j` with the number of walks of exactly $n$ steps.

The question in §3.07 uses lower bounds. In `feasible`, a single spanning subgraph of $U$ must meet the demands simultaneously for every length and every ordered pair, including equal endpoints. To prescribe one odd length, set the other demands to zero. With unrestricted ties take $U=K_N$. The formula in `capacity` multiplies both sides by $N$ to avoid division. It includes length zero and agrees with [Barry’s Theorem 11.1 and proof](https://cs.uwaterloo.ca/journals/JIS/VOL10/Barry3/barry501.pdf#page=19).

## Missing ties

The budget is an extra condition. `Budget G m` counts exactly $m$ unordered edges in the complement. The forbidden set `part G i` contains $i$ and every other vertex to which $i$ has no edge. Thus `size G i` is one plus the complement degree. Under `Paired G` the missing edges form a matching and `ends G` consists of its endpoints.

For the budget tests, `Fits` and `Width` use the ordered off-diagonal entries of an integer array $H$. Demands can differ by direction. `Allowed` requires both directions of each missing pair to have demand at most $F$, where $F$ is `floorCount N m n`. Write $g=2^{n-1}$ for `gap n`. The separation theorem and its applications assume odd $n\ge3$, $1\le m$, $2m\le N$ and either $N\ge3n^2+5$ or $n=3$ and $N\ge10$.

## Comparison targets

The exported declarations belong to `WalkMinimaChallenge`.

| Manuscript | Declaration | Statement |
| --- | --- | --- |
| Theorem 1 | `feasible` | Some spanning subgraph meets all demands exactly when the allowed graph does. |
| Theorem 2 | `capacity` | Evaluate each entry of every complete graph power. |
| Lemma 3 | `budget_iff` | Total forbidden ordered steps equal $N+2m$ exactly at budget $m$. |
| Lemma 4 | `pairing` | A prescribed set can be the endpoint set of a deleted matching of size $m$ exactly when its cardinality is $2m$. |
| Lemma 5 | `paired_walks` | For a deleted matching, evaluate each positive power using `base` and the correction for endpoints in the same part. |
| Lemma 6 | `first_order` | At length $t+3$, with forbidden sizes bounded by $D$ and total at most $2N$, the remainder lies between $0$ and $(t+3)(D+t)DN^t$. |
| Lemma 7 | `cube_obstruction` | If $2m\le N$, $N\ge10$ and missing edges share a vertex, some off-diagonal cubic entry is at most $F-(N-5)$. |
| Theorem 8 | `separation` | For a deleted matching the off-diagonal counts on missing pairs, across matched pairs and at unmatched vertices are respectively $F$, $F+g$ and strictly above $F+g$. Any other deletion gives an entry strictly below $F-g$. |
| Theorem 9 | `middle` | In the interval $[F-g,F+g]$, a budgeted graph meets the demands exactly when its complement is an allowed matching. |
| Theorem 10 | `narrow` | At spread at most $g$, feasibility is equivalent to existence of an allowed matching of size $m$. |
| Theorem 11 | `frontier` | At spread at most $g+1$, require an allowed matching whose distinct endpoints have mutual demands at most $F+g$. |
| Theorem 12 | `encoding` | With demands $F+g+1$ on conflicts and $F$ elsewhere, a graph at budget $m$ qualifies exactly when its missing edges form a matching with independent endpoint set. |
| Corollary 13 | `endpoint_sets` | For these demands a prescribed endpoint set is achievable exactly when it is independent and has size $2m$. |

## Verification boundary

Theorems 9 and 12 characterize individual graphs. Theorems 10 and 11 decide existence, so a feasible instance can admit additional solutions whose missing edges meet. Corollary 13 specifies the set of endpoints, which can admit different pairings.

The [audit](../lean/scripts/Audit.lean) traces dependencies in the library and Solution. The [comparator](../lean/palomar/WalkMinima/comparator.json) permits `propext`, `Classical.choice` and `Quot.sound`. The [replay script](../checks/replay.py) checks proof exports with Lean, Nanoda and verified Con-Ron. The [finite examples](../checks/walks.py) run separately. The manuscript supplies the algorithms, input encodings, running times, reductions and complexity classifications for NP, W[1] and #P. Those arguments lie outside the formal targets.
