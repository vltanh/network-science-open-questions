# Formal statements and scope

The [Challenge](../lean/palomar/TreePrimes/Challenge.lean) and [Solution](../lean/palomar/TreePrimes/Solution.lean) use the namespace `TreePrimesChallenge`. The library is under [TreePrimes](../lean/TreePrimes). [Proof dependencies](paper_routes.tsv) use labels in the [manuscript](paper.pdf).

The index $n$ of the expansion starts at one. The function `odds a` denotes $(2a-1)!!$ for $a>0$ and the empty product at zero. The rational `moment a` is this product divided by $2^a$. The functions `integrated`, `term` and `coeff` represent $I_{n,j}$, $T_{n,j}$ and $s_n$. All sums are over $0\le j\le\lfloor n/2\rfloor$. The function `gauss` is the finite sum of products of the ratios in Lemma 2. Natural subtraction at the auxiliary index zero gives `coeff 0 = 1`. This value belongs to the finite identities in Theorems 3 and 4 and lies outside the asymptotic series.

The rational valuation is `padicValRat` and the natural valuation is `multiplicity`. Since Lean assigns valuation zero at zero, Theorem 4 includes nonvanishing. For $q\ge5$, `level n q` denotes $E_q(n)$. The exponent `bound n p` uses powers $p^i$ through $4n$, beyond which the level and factorial contributions vanish.

| Manuscript | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `expansion` | The integrated Taylor terms sum to the double factorial expression. |
| Lemma 2 | `adjacent` | Adjacent summands obey the hypergeometric ratio at each required index. |
| Theorem 3 | `formula` | The finite coefficient sum equals the terminating Gauss polynomial times its prefactor. |
| Theorem 4 | `two` | The coefficient is nonzero and has the asserted valuation at two. |
| Lemma 5 | `tripling` | Tripling the length of an odd product increases its valuation at three by the original length. |
| Theorem 6 | `three` | The valuation at three equals that of the central binomial coefficient. |
| Lemma 7 | `quotient` | The difference of factorial floors at a prime power has the stated lower bound. |
| Theorem 8 | `valuation` | At every prime from five onward the coefficient valuation dominates the sum of the level bounds. |
| Corollary 9 | `denominator` | The reduced denominator is the specified power of two. |
| Corollary 10 | `coverage` | Every prime from five through three times the index minus two divides the reduced numerator. |
| Theorem 11 | `sharp` | For each prime from five onward one summand attains the bound and has minimal valuation. |
| Lemma 12 | `interval` | The contribution beyond that of the odd product is an indicator of the residue interval. |
| Lemma 13 | `window` | The residue and quotient conditions are equivalent to the interval with open lower endpoint. |

## Quantifiers and limits

Theorem 11 has the prime outside the existential quantifier for the index $j$. For each prime the digit construction attains all relevant levels at once. The minimizing index may depend on the prime. The upper endpoint of the interval in Lemma 13 is included and the lower endpoint is excluded, for every integer $q\ge5$.

The analytic identification of the integrated terms, bounds for the Taylor remainder, connection with the graph model, algebraic generating function, product formula for the greatest common divisor and use of the prime number theorem are manuscript arguments. The [exact checks](../checks/verify.py) test the identities and digit construction at finite indices.
