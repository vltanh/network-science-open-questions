# Formal statements and scope

The [Challenge](../lean/palomar/PrimedExcess/Challenge.lean) and [Solution](../lean/palomar/PrimedExcess/Solution.lean) use the namespace `PrimedExcessChallenge`. The library is under [PrimedExcess](../lean/PrimedExcess). [Proof dependencies](paper_routes.tsv) use labels in the [manuscript](paper.pdf).

A family of rational formal power series $F_j$ stores $q_{rd}=e'_{rd}/g_{rd}$ from equation (1) of the manuscript as the coefficient of $z^d$ at $j=2r-d$. Conversely $r=(j+d)/2$, so the valid indices are exactly $j,d\ge0$ with $j+d$ even. The predicate `law` requires $[z^0]F_0=1$ and the residual in equation (5) to vanish at those positions. The natural number subtractions $j-1,j-2$ truncate at zero. If the corresponding integer index would be negative, the multiplier contains $j$ or $j(j-1)$ and vanishes. Multiplication by $z^s$ in `atShift` gives zero at $d<s$.

The function `orderParam` denotes $m=3j+d+3$, odd on the prescribed indices. The predicate `adapted` requires $V(0)=J(0)=1$, $DV=3(J-V)$ and equation (3). The functions `col`, `newton` and `diagonal` give $V^jJ$, the Newton polynomial in $j$ and its composition with $2r-d$, respectively.

| Manuscript | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `scaling` | Multiplication by 108 divided by m minus six takes equation (7.26) to the normalized residual. |
| Lemma 2 | `unique` | Increasing j plus twice d determines the entries at every prescribed position. |
| Theorem 3 | `construction` | A pair of series with constant terms one satisfies the derivative and quadratic conditions. |
| Lemma 4 | `initial` | The coefficient of degree one of V equals negative one. |
| Lemma 5 | `compatibility` | Differentiation relates the quadratic equation to the remaining differential term. |
| Theorem 6 | `columns` | The differential residual vanishes in every column. |
| Lemma 7 | `transfer` | The Euler derivative converts shifted powers to coefficients of neighboring columns. |
| Lemma 8 | `projection` | At even j plus d the differential residual gives the full recurrence with the prescribed shifts. |
| Theorem 9 | `solves` | The column series solve the recurrence and have the specified initial entry. |
| Lemma 10 | `values` | The Newton polynomial agrees with the column coefficients at all nonnegative integers. |
| Theorem 11 | `top` | The Newton polynomial has exact degree d and the stated leading coefficient. |
| Lemma 12 | `root` | For positive deficiency the excess polynomial vanishes at d divided by three minus one half. |
| Theorem 13 | `formula` | Every normalized solution has the closed form with exact degree, leading coefficient and prescribed root. |

## Limits of the formal results

Theorem 3 constructs a pair by coefficientwise contraction. Theorem 9 supplies the recurrence solution, so the hypothesis on the family in Theorem 13 is inhabited. Theorem 13 uses a single pair $V,J$ for all $d$ and all $r$ with $d\le 2r$. Agreement is asserted only on the positions prescribed by the recurrence.

The formal starting point is equation (7.26) of Janson, Knuth, Łuczak and Pittel. Their enumeration of multigraphs, the coupled recurrences (7.24) and (7.25) and the cancellation of the factorial weights leading to (7.26) are external inputs. The [finite checks](../checks/verify.py) compute the coupled recurrences directly and compare them to the polynomial solution.
