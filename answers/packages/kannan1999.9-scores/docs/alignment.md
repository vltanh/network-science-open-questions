# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/ScoreLift/Challenge.lean) · [Solution](../lean/palomar/ScoreLift/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `ScoreLift` and the comparison namespace is `ScoreLiftChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `orbit` | A score preserving action of prime power order preserves the count modulo the prime on passing to fixed tournaments. |
| Lemma 2 | `cycleDegree` | The translated difference rule gives the same win total at each player. |
| Lemma 3 | `cycleCount` | Opposite pairs give a power of two choices at odd order. |
| Theorem 4 | `regularCount` | The number of regular tournaments of odd prime power order agrees with the cyclic count modulo the prime. |
| Lemma 5 | `rowsForced` | The vector of player indices forces the transitive orientation. |
| Lemma 6 | `blocks` | The prescribed games form a tournament invariant under independent column shifts. |
| Lemma 7 | `shape` | Every invariant tournament arises from the displayed block rules. |
| Lemma 8 | `totals` | Row and column player scores separate the two outer tournaments, the table margins and the cyclic games. |
| Theorem 9 | `scores` | The target scores are equivalent to the prescribed margins and the required outer score vectors. |
| Theorem 10 | `factor` | Fixed tournaments give the product of the binary table count, regular count and cyclic factors modulo the prime. |
| Theorem 11 | `congruence` | A prime power number of columns gives an explicit power of two times the table count modulo the prime. |
| Lemma 12 | `close` | Almost central row margins bound the doubled score deviations by four times the square of the prime. |
| Theorem 13 | `recover` | The scaled residues uniquely identify the binary table count when the prime product exceeds the size of the space of binary arrays. |

A `Fiber` consists of all Boolean win matrices with zero diagonal, opposite results on reversed distinct pairs and the designated scores. `Players m l p` is the disjoint union of row indices and pairs of a column index and a residue modulo $p$. `Tables r c` consists of binary arrays with the stated row and column sums. The theorem `congruence` concerns the full finite counts on these sets. In `close`, natural number subtraction truncates a negative difference to zero.

In the application of `congruence`, `l` is the padded width $p^k$. For `recover` it is the original width. The padding bijection explains why these counts agree. Reconstruction in Lean is uniqueness from a set of residues. The manuscript supplies prime selection, the reconstruction algorithm, padding, realizability, the asymptotic score window, the complexity argument, the staircase Kostka identity and the appendix on binary table hardness.
