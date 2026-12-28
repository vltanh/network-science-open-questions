# Formal correspondence

[Paper](paper.pdf) · [Challenge](../lean/palomar/ClanBounds/Challenge.lean) · [Solution](../lean/palomar/ClanBounds/Solution.lean) · [Proof routes](paper_routes.tsv)

Each row names a declaration in `ClanBounds`. The comparison uses the same name in `ClanBoundsChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `tight` | A boundary edge precludes decreasing either index while retaining the corresponding diameter bound. |
| Lemma 2 | `closed` | Equivalence with the internal bound at the smaller index in the absence of a boundary edge. |
| Theorem 3 | `ceiling` | A clan with a boundary edge and unequal indices satisfies $m+2\le 2n$. |
| Lemma 4 | `antipode` | Common antipode to prescribed words over the alphabet of size five. |
| Theorem 5 | `ground` | The Hamming base satisfies the induced diameter bound and ambient clique maximality. |
| Lemma 6 | `middle` | Full chains in a set of induced diameter at most $m$ have a pair of ends less than $n$ apart in Hamming distance. |
| Theorem 7 | `barrier` | No strict superset of the base has induced diameter at most $m$ in the stated range. |
| Theorem 8 | `construction` | The explicit graph realizes the indices with a boundary edge. |
| Theorem 9 | `spectrum` | Existence over finite simple graphs if and only if the numerical conditions hold. |

## Representations

The graph is Mathlib's `SimpleGraph`. The distance predicate `Near G S x y k` describes a walk inside $S$ with at most $k$ steps. Its recursive clause allows either an edge or waiting in place, so removing waits gives a walk of length at most $k$ and padding with waits admits every shorter walk. The lemmas in [Walk](../lean/ClanBounds/Walk.lean) prove padding, reversal, concatenation, restriction to a closed set, the ball bound and comparison with a potential. The maximality conditions in `Clan` quantify over all supersets. The strict upper bound is written additively to avoid truncated subtraction.

In [Defs](../lean/ClanBounds/Defs.lean), `Label m n` separates words from private internal vertices. A chain's index $i$ in Lean represents position $i+1$ in the paper. The predicates `Full` and `gap` encode presence of all internal vertices and Hamming distance to the nearer end. [Potential](../lean/ClanBounds/Potential.lean) proves the profile construction on full and broken chains. [Lower](../lean/ClanBounds/Lower.lean) compares a full chain with the one realizing the largest endpoint gap. Arithmetic on naturals clips the lower profile at zero. The exceptional pair $(1,1)$ uses a path on three vertices.

The cited works supply context and definitions. The classification uses no external graph theorem beyond Mathlib. Independent mathematical review by an expert remains open.
