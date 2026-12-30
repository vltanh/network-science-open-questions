# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/HallTables/Challenge.lean) · [Solution](../lean/palomar/HallTables/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `HallTables` and the comparison namespace is `HallTablesChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `newton` | A family satisfying the coefficient recurrence is the degree indicator. |
| Lemma 2 | `pivot` | Alternating comparisons omitting one axis recover the full dominance test under mass order. |
| Lemma 3 | `inject` | Retained coordinates determine a point of a given mass. |
| Lemma 4 | `sweep` | On a fresh axis the new comparison is obtained by a line sum. |
| Theorem 5 | `transfer` | The signed sum of all stages with every axis processed equals the row transfer under the coefficient recurrence. |
| Lemma 6 | `profile` | A scaled bivariate coefficient factors into a binomial, a power of two and a univariate coefficient. |
| Lemma 7 | `differential` | The univariate product satisfies the displayed differential identity. |
| Theorem 8 | `coefficients` | The initial coefficients and three-term recurrence hold for all nonnegative exponents and indices. |
| Theorem 9 | `stream` | The accumulator times a final factorial equals the weighted sum for an arbitrary integer sequence in the indicated range. |

`Point q` uses natural coordinates indexed from zero. In `Newton` the inner index `k` denotes the deleted amount minus one. Its bound ensures ordinary subtraction. In `transfer` the test `x ≤ y` guards subtraction. The stage `stage A f i S y` ignores the pivot even when `i` belongs to `S`. The signs, order tests and cap in `sweep` include ties on axes after the pivot and exclude them before it.

`sheet` uses the inner indeterminate for $u$ and the outer indeterminate for $2v$. Extracting degree $j$ in $v$ thus multiplies the outer coefficient by $2^j$, applied explicitly in `profile`. When $j>d$, the binomial vanishes and the truncated natural difference $d-j$ is immaterial. In `stream` the bound $2b\le n$ ensures each evaluated update uses ordinary nonnegative differences.

The manuscript justifies the Hall pairing, contraction, derivation of `Newton`, assembly of the row transfers and profile dot products, general bounded-margin procedure, and operation and storage estimates. The comparison checks the identities used in those arguments. It does not verify the C++ or Python programs, timing measurements or end-to-end table count.
