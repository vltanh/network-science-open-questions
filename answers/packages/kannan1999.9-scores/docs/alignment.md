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
| Theorem 14 | `feasible` | A score vector within a quarter of the order from the mean is realizable if its total is correct. |
| Theorem 15 | `padCount` | Appending full and empty columns gives a bijection on binary tables. |
| Theorem 16 | `paddedQuery` | The padded tournament is realizable, has the stated order and deviations, and recovers the unpadded count modulo the prime. |
| Theorem 17 | `supply` | The stated quadratic interval contains more than $t$ primes above $A$. |
| Theorem 18 | `reconstruct` | The actual tournament counts over this prime interval determine the original table count, with the promise valid for every query. |
| Theorem 19 | `connected` | A strict bound on doubled deviations gives a directed walk between any two players in each realization. |
| Theorem 20 | `split` | The padded columns supply disjoint sets of equal size at opposite deviations and an exact count of the other players. |
| Theorem 21 | `coefficient` | The coefficient of the product over pairs is the number of tournaments with the specified scores. |
| Theorem 22 | `staircase` | The integer polynomial quotient of the staircase alternants exists uniquely and has the tournament counts as its coefficients. |
| Theorem 23 | `batchData` | For bounded equal-total margins of positive dimensions every prime gives a realizable score list, with the congruence, connectivity and equal groups. The prime product exceeds the number of binary arrays. |
| Theorem 24 | `batchRecovery` | The explicit decoder recovers the binary table count for all lists, including empty dimensions and invalid margins, from any oracle correct on the queries. |
| Theorem 25 | `batchSizes` | The prime list, unary queries, binary answers and integer expressions in the decoder have explicit size bounds. |
| Theorem 26 | `batchBand` | For any positive real exponent, a single padding exponent works for all inputs and gives a uniform little-o bound as the order increases. The decoder needs only answers in the band. |
| Theorem 27 | `contentCount` | Sorting into decreasing order preserves length and the band. The staircase coefficient there is the labelled count. |
| Theorem 28 | `kostkaRecovery` | The decoder accepts a staircase oracle required to be exact only for decreasing contents with a positive coefficient and scores in the band. |

A `Fiber` consists of all Boolean win matrices with zero diagonal, opposite results on reversed distinct pairs and the designated scores. `Players m l p` is the disjoint union of row indices and pairs of a column index and a residue modulo $p$. `Tables r c` consists of binary arrays with the stated row and column sums. The theorem `congruence` concerns the full finite counts on these sets. In `close`, natural number subtraction truncates a negative difference to zero.

Theorem 16 uses $b=\lfloor(p^k-n)/2\rfloor$ full columns and $p^k-n-b$ empty columns. The number of players is $N=m+p^{k+1}$. Theorem 18 takes every prime in the specified interval, checks realizability and the doubled radius bound $4p^2$ for each query, and proves uniqueness of the original count among candidates at most $2^{mn}$. The original table count itself satisfies the congruences by Theorem 16. No hypothesis that the original margins are realizable occurs in these statements.

Theorem 19 expresses strong connectivity by the reflexive transitive closure of the win relation. In Theorem 20 a full column has score $(N-1-m)/2$ and an empty column has score $(N-1+m)/2$. Both sets contain $bp$ players. These facts require no realizability assumption.

Theorem 21 counts labelled choices of winners over an arbitrary finite linear order. In Theorem 22 the variables are indexed from zero. The Vandermonde matrices use increasing powers, reversing the columns of both alternants. The signs cancel. The determinant relation in the integer polynomial ring includes a nonzero denominator and uniqueness of the quotient. Coefficients are taken at the given labelled scores.

The list `batch k r c` uses explicit player labels. A query has the row players first, then each block of column players in cyclic order. The terms for `decode` use modular exponentiation. `batchBand` quantifies over a single padding exponent chosen for each positive real $\alpha$ and controls all input lists. The length bounds count unary magnitudes with a delimiter and binary digits with length zero at the integer zero.

The content list is sorted in decreasing order with its zeros retained. `stairSchur` specifies the quotient by its polynomial equation, and Theorem 22 gives its existence and uniqueness. `kostka` takes the natural number represented by an integer coefficient, which Theorem 22 shows is nonnegative. `kostkaRecovery` uses correctness of the coefficient oracle only at positive counts in the prescribed band.

The binary table hardness result of Liu and Meng, the complexity model, the witness algorithm and running time analysis are in the manuscript.
