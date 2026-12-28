# Formal scope

The [manuscript](paper.pdf) studies Friedman's sum over compressed irreducible walks in the permutation model. An immediate reversal is disallowed, including in the weights for a type. The external factor is the number of reduced words of a given length.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `balance` | Equal incoming and outgoing totals force full degree at reached vertices. |
| Lemma 2 | `escape` | Loss from every nonempty subset gives exponential decay in blocks of time. |
| Lemma 3 | `slices` | Summing an envelope depending on the larger length yields an exponential error. |
| Lemma 4 | `moment` | A geometric function contracts under the lazy radial transition. |
| Lemma 5 | `isolate` | Limits at positive integers determine the constant term of a family of polynomials. |
| Lemma 6 | `identify` | Escaping probability laws identify the polynomial from the limit of its averages. |
| Theorem 7 | `evaluate` | The scaled trace and type assumptions determine the principal polynomial at a fixed order. |

## Data and assumptions

In the [Challenge](../lean/palomar/WalkTypes/Challenge.lean), `survive` is iteration from the all-ones vector. The arguments of `balance` are local orientation counts. Their use in a transition matrix on edges is in the manuscript. The laws in `avg` use the range from zero through the duration. The recurrence in `moment` specifies averages of every test function, with a separate transition at zero.

For `evaluate`, the sample size is $a2^L$ and the duration is $bL$. The input $U(a,L)$ represents the averaged trace with saturated trajectories and the empty reduced word omitted. The array $u(i,k,m)$ represents the coefficient of order $i$ and reduced length $k$ from compressed length $m$. The polynomial $A_m$ is the principal contribution for order $r$, including the normalization by the number of reduced words. The comparison uses $n^j$ times the coefficient of order $r-j$. This expresses multiplication of the whole centered expansion by $n^r$.

The theorem assumes the bound (5), vanishing of terms with $m>k$, a polynomial equal to the sum at nonnegative integers, the radial law and the trace limits (6) and (7). It proves absolute summability at each length and identifies that polynomial. In Lean the sum notation alone uses a total operation, so Lemma 3 supplies convergence independently. See the [proof routes](paper_routes.tsv).

The enumeration of types, rational expansion in inverse size, polynomial bounds on the edge label sums, verification of (5), coefficientwise convergence and the graph arguments giving (6) and (7) are manuscript proofs. The formula for the ordinary trace including saturated components is in the manuscript. The permutation graph result has no end-to-end formal proof.

## Checks and context

The [exact checks](../checks/walks.py) compare partial-permutation exposures against complete permutation tuples. They compare the saturated trace against independent counts on invariant subsets, extract inverse-size coefficients and verify the lowest coefficient by cyclic lengths, roots and tails. The lazy-length tests enumerate words before cancellation and check uniformity given the reduced length and the geometric moment estimate.

[Friedman, Kahn and Szemerédi, Section 3](https://doi.org/10.1145/73007.73063) and [Friedman, Section 4](https://www.cs.ubc.ca/~jf/pubs/web_stuff/iseigen.pdf) pose the principal polynomial question. [Friedman, Sections 2 and 5](https://arxiv.org/abs/cs/0405020) distinguishes principal terms and square-root errors. [Friedman and Kohler II](https://arxiv.org/abs/1911.05705) treat type-specific expansions of strictly nonbacktracking walks. [Part III](https://arxiv.org/abs/1911.05710) treats certified traces and [Part VI](https://arxiv.org/abs/1911.05775) uses expansion on medium sets. [Friedman and Puder](https://arxiv.org/abs/2006.13605) explain the primitivity rank estimates of [Puder](https://doi.org/10.1007/s00222-014-0560-x) and [Puder and Parzanchevski](https://doi.org/10.1090/S0894-0347-2014-00796-7). Priority for the all-order evaluation and the interpretation of the completed components remains open to review.
