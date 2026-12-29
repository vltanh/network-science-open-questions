# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/FlowBisection/Challenge.lean) · [Solution](../lean/palomar/FlowBisection/Solution.lean) · [Dependencies](paper_routes.tsv)

The library namespace is `FlowBisection` and the comparison namespace is `FlowBisectionChallenge`. The challenge takes a natural-valued distance satisfying the geodesic identity of Section 2. `BallCut` requires a separating set for a pair of full balls. `Necessary` adds the scaled verification flow bounds for a source of size $a$. Width $b$ gives a lower bound on the candidate size. The number $F$ denotes flow after scaling capacities by $d$.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | `noRadius` | Incompatibility of ball separation and capacity bounds for geodesic distances bounded by four and width above $d(d+1)$. |
| Theorem 2 | `powerFamily` | Incompatibility at degree $m^4$ and width $m^9$ for $m$ at least two. |
| Lemma 3 | `histories` | Geometric layer growth from marked switching count inequalities. |
| Lemma 4 | `projection` | Failure fraction comparison using nonnegative masses. |
| Lemma 5 | `smallBoundary` | Strict boundary margin from the low and high degree bounds. |
| Lemma 6 | `improving` | Existence of an improving index from aggregate and individual bounds. |
| Lemma 7 | `certificate` | Strict dominance from the spectral lower bound and scaled flow inequality. |
| Lemma 8 | `exchange` | Strict comparison of widths from the exchange inequalities. |

The index set in Lemma 6 is a finite set of natural vertex labels. In Lemma 7, `loss` denotes the left side of (6). The graph interpretation of the numerical assumptions, the switching construction, probability estimates, mixing and local improvement argument, and max-flow and spectral reasoning remain manuscript proofs. The comparison gives no formal probability estimate or implementation of the algorithm.
