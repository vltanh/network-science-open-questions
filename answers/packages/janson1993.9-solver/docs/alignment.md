# Formal statements and scope

The [Challenge](../lean/palomar/ExcessSolver/Challenge.lean) and [Solution](../lean/palomar/ExcessSolver/Solution.lean) use the namespace `ExcessSolverChallenge`. The library is under [ExcessSolver](../lean/ExcessSolver). [Proof dependencies](paper_routes.tsv) use labels in the [manuscript](paper.pdf).

`S` is the ring of rational formal power series. In `P`, the polynomial ring on `Fin 3`, the variables at indices 0, 1 and 2 are $z,v,w$. The map `sub f` sends them to $z,F,DF$ and `origin` sends them to $0,1,0$. The first index of `part` specifies a partial derivative. The pivot $A_v^*+nA_w^*$ is required to be nonzero at every positive integer in `regular`. Both `ordinary` and `primed` are the integer polynomial forms of the equations in the manuscript.

A `Term` contains a rational scalar and natural numbers for the shift, column and derivative order. The numerator includes the power of $H$ needed for a common bound $h$ on these orders. Its coefficient interpretation in `entry` uses a factor $d^k$, including the value one when $k=d=0$. Multiplication by $z^s$ gives zero when $s>d$. The polynomial `newton` uses descending factorials divided by $k!$ for the binomial basis.

| Manuscript | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `response` | At the first possible unequal index, substitution changes by the pivot times the change in the coefficient. |
| Theorem 2 | `construction` | A regular equation has a unique solution with constant coefficient one. |
| Lemma 3 | `slope` | The first pivot times the linear coefficient equals the negative initial partial derivative in the series variable. |
| Proposition 4 | `instances` | The recovered equations are regular and their initial slope ratios are one and negative one. |
| Lemma 5 | `chain` | Euler differentiation of the substituted polynomial satisfies the chain rule. |
| Lemma 6 | `elimination` | Polynomial differentiation removes the second series derivative on every solution. |
| Lemma 7 | `jets` | Repeated Euler differentiation gives the polynomial numerators after multiplication by the prescribed common powers. |
| Theorem 8 | `certificate` | A divisibility identity specialized to a finite family of terms implies their coefficient identity at every degree. |
| Lemma 9 | `values` | The Newton polynomial gives the intended coefficient at every natural argument. |
| Theorem 10 | `top` | The Newton polynomial has exact degree and leading coefficient under the nonzero slope condition. |
| Theorem 11 | `sound` | One series realizes all the polynomial conclusions and satisfies every relation certified by the divisibility test. |

## Quantifiers and limits

Theorem 11 chooses a single series for all degrees and columns. For any finite indexing set and any terms with orders bounded by $h$, divisibility by $A$ of the sum of numerators times $v^\ell$ suffices at every $d$. This includes repeated terms. In the application, fix $j\ge0$, specialize equation (8) and multiply by $v^j$. Delete terms with $j+\sigma<0$, whose scalar factors vanish. The remaining column indices $n=j+\sigma$ are natural numbers. With $h=3$ and $\ell=2$ this gives precisely the divisibility hypothesis.

The discovered multipliers have constant term one under `origin`. Regularity of both equations is a Lean result. The [solver](../checks/solver.py) handles the bounded search, factorial cancellation, parity conditions and particular polynomial divisions. Lean takes the divisibility identity as a hypothesis. The connection of the inputs with the original graph enumeration, this specialization, triangular uniqueness, composition with $2r-d$, root evaluations and ordered tree formula are manuscript arguments. The [independent checks](../checks/verify.py) test the coupled recurrences, including the primed auxiliary entry at $2r+1$.
