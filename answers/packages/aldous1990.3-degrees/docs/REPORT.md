# Formal scope

The [manuscript](paper.pdf) addresses [Aldous, Conjecture 13](https://doi.org/10.1137/0403039) by a finite inequality. The [challenge](../lean/palomar/TreeDegrees/Challenge.lean) and the [proof routes](paper_routes.tsv) use the following correspondence.

| Draft | Lean result | Content |
| --- | --- | --- |
| Theorem 1 | `matrixTree` | The weighted parent polynomial evaluates to the marked Laplacian determinant. |
| Theorem 2 | `factors` | The factor parameters are nonnegative, include zero and have bounded sum. |
| Lemma 3 | `smoothing` | Balancing linear factors increases normalized coefficient prefix sums. |
| Theorem 4 | `dominance` | A bound on the neighbor degree sum gives binomial domination. |
| Theorem 5 | `sharp` | The complete network has polynomial $z(z+r)^{r-1}$. |
| Lemma 6 | `binomialTail` | The binomial benchmark satisfies a quantitative Poisson estimate. |
| Theorem 7 | `aldous` | The same estimate holds under a pointwise bound on neighbor degrees. |

## Interpretation

The root is represented by `none` as a parent value. The other vertices split into $a+1=r$ neighbors and $b$ nonneighbors. The network has a unit edge to each neighbor. Weights away from the root are symmetric, nonnegative and zero on the diagonal. The connectedness hypothesis of the unweighted problem supplies positive total tree mass. The determinant identity itself requires no such hypothesis.

A parent map has property `Rooted` if every nonempty subset of nonroot vertices has a parent edge leaving it. On a finite set this is equivalent to every parent chain reaching the root. Indeed a closed set traps each chain that starts in it, and a failing chain has a nonempty closed range. The positive-weight maps are precisely the orientations of spanning trees toward the root in the support graph. The only nonconstant arc factors are root edges, each of weight $z$. An edge to the root from a nonneighbor gives a vanishing contribution.

The function `cdf` divides the sum of coefficients through its threshold by the polynomial evaluated at one. Thus `cdf (trees G) (k + 1)` is the probability that the excess degree is at most $k$. The binomial benchmark uses `bin a d`, which has success probability $1/(1+d)$ after normalization. Taking $d=r$ in Theorem 4 uses only the average degree condition. Theorem 7 uses the pointwise version, sufficient for regular graphs. Theorem 4 and Lemma 6 give the bound under the average condition as well.

The equivalence with the undirected graph model and probability laws, the limiting inequality, the example with forced incident edges, uniqueness at nontrivial thresholds, the sharp additive error and the averaged total variation estimate are manuscript arguments. The Lean formulation uses finite parent maps directly. It does not depend on a probability space implementation or require a Bernoulli representation theorem as a hypothesis.

## Checks and context

The [finite checks](../checks/degrees.py) use Prüfer words and a subset sum transform on all simple labelled graphs of orders two through six, with vertex zero as root. Relabelling covers every choice of root. The tests use integer cross-products for the lower tails, check strictness under the local condition and test the complete graph polynomial. On weighted examples through order seven the script compares parent enumeration, Prüfer words and determinant evaluations, including disconnected instances and negative arguments. It checks the Poisson comparison and additive error formula for degrees one through 120 using decimal arithmetic at 65 digits with tolerance $10^{-60}$.

[Lyons and Peres, p. 125](https://rdlyons.pages.iu.edu/prbtree/book.pdf) discuss the classical Bernoulli representation. [Klenke and Mattner, Section 1.5](https://arxiv.org/abs/0903.1361v2) give a comparison criterion that also yields the smoothing lemma. [Burton and Pemantle, Section 5](https://doi.org/10.1214/aop/1176989121) obtain local behavior under extra conditions. The results of [Nachmias and Peres](https://doi.org/10.1007/s00440-021-01072-2) and [Kúsz](https://arxiv.org/abs/2512.25001v2) concern sampled roots. The draft uses the trace bound to obtain a finite extremal law at a prescribed vertex. Priority for that comparison remains open to review.
