# Formal scope

The [manuscript](paper.pdf) concerns the permutation model. The [Challenge](../lean/palomar/TraceOrders/Challenge.lean) gives an abstract test for the orders of an expansion and supporting estimates.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `freeSegments` | Bound the product of the labeling and segment rates. |
| Lemma 2 | `loopRates` | Isolate the real root above two of the cubic and compare its powers. |
| Lemma 3 | `tailSum` | Evaluate the finite geometric sum for conjugating prefixes. |
| Lemma 4 | `separation` | Isolate a coefficient from limits at integer arguments. |
| Lemma 5 | `sampling` | An aggregate fit controls the difference at each index on an exponential sequence. |
| Theorem 6 | `necessary` | A limiting value and a detectable rate imply a constant polynomial and the rate inequality. |
| Lemma 7 | `absorption` | An admissible rate contributes at most the larger error scale. |
| Theorem 8 | `sufficient` | Upper bounds on individual errors imply the aggregate estimate. |
| Theorem 9 | `sharp` | Characterize admissible polynomials and rates under the stated coefficient assumptions. |
| Lemma 10 | `criterion` | Clear the normalization by powers of the alphabet growth rate. |
| Lemma 11 | `uniformBound` | Absorb an extra factor by a stronger rate inequality or a bound in terms of length. |

## Data and hypotheses

The array $T(n,k)$ represents the expected fixed point count averaged over reduced words and multiplied by $n^r$. The expected number of words fixing one specified point is $2dq^{k-1}T(n,k)/n^{r+1}$. The comparison `scaled` uses $n^{r-i}$ times each coefficient $A_i(k)$. The predicate `Taylor` bounds the remaining scaled error by a polynomial in $k$. The predicate `Fits` tests the error for proposed polynomial approximants, allowing the additional term proportional to $n^r/s^k$ with $s=\sqrt q$.

For `sharp` the coefficients approach constants $w_i$ with errors at most $Ck^h b_i^k$ for $0\le b_i<1$. Whenever $qb_i^2>1$, `Detects` requires absolute errors at least $\delta b_i^k$ for all sufficiently large $k$, for some $\delta>0$. Sampling at $n=a q^t$ and $k=2rt$ separates the indices without assuming a sign for their errors. For orders at least $d$ when $d\ge3$, `necessary` applies to index $d-2$ alone. The [proof routes](paper_routes.tsv) record dependencies between numbered statements.

The unnumbered main theorem is a manuscript application. The graph model, the Taylor estimate for words, the count of critical subgroups, the verification of `Detects` and the coefficient upper bounds lie outside the formal proofs. The same applies to the passage to the exact order formulas, asymptotics, the absolute constants and the calculation at index zero. There is no end-to-end formal proof of the answer to the graph question.

## Finite checks

The [program](../checks/orders.py) computes the first inverse-size coefficient by tracing partial bijections named in order of first appearance. It compares this with a separate enumeration by circuits and subdivided rank-two graphs, both for cyclically reduced words and after adding conjugating prefixes. The latter enumeration extends through length 128 for the examples in the manuscript. Every assignment, symmetry factor and trace coefficient uses integers. The displayed normalized ratios use floating point after rational isolation of the cubic root. These samples test the predictions without proving asymptotic rates.

The program checks the transfer trace of the subdivided bouquet, the exact power comparisons for its root and the finite threshold table. It tests the order just above $\sqrt q/2$ and the obstruction at $r=d$ over $3\le d\le200$.

## Source comparison

[Friedman, Kahn and Szemerédi, Theorem 3.3](https://doi.org/10.1145/73007.73063) and [Friedman, Theorem 2.18](https://www.cs.ubc.ca/~jf/pubs/web_stuff/iseigen.pdf) have a term $(ckid)^{ci^2}$ beginning at $i=0$. Under $0^0=1$ the absolute error at zero would be $O(q^{-k/2})$, contradicted by equation (4). The simplified bound in Theorem 2.18 permits a polynomial factor at zero. The draft treats both readings.

[Friedman's memoir, Theorem 2.12](https://arxiv.org/abs/cs/0405020) concerns coefficientwise bounds. [Friedman and Kohler II](https://arxiv.org/abs/1911.05705) discuss the upper growth rates. [Friedman and Puder](https://arxiv.org/abs/2006.13605) apply the primitivity rank method to nonbacktracking traces. [Puder and Parzanchevski, Theorem 1.8](https://arxiv.org/abs/1202.3269) give the fixed-word expansion. [Puder, Proposition 4.3, Theorem 8.2 and Remark 8.4](https://arxiv.org/abs/1212.5216) give the rank counts and identify the role of minimal cores. [Puder and Wu](https://arxiv.org/abs/1304.7979) and [Rivin](https://arxiv.org/abs/math/0302083) supply bounds for primitive words. Priority for the threshold formulas and the exceptional rank-two correction remains open to review.
