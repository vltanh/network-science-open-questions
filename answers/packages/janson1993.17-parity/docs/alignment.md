# Formal statements and scope

[Manuscript](paper.pdf) · [Definitions](../lean/KernelParity/Defs.lean) · [Challenge](../lean/palomar/KernelParity/Challenge.lean) · [Solution](../lean/palomar/KernelParity/Solution.lean)

## Objects and labels

The [original question](https://doi.org/10.1002/rsa.3240040303) concerns reduced strongly connected multidigraphs of excess $r>0$. For any $n$, `Graph n` is a natural number matrix on `Fin n`. Its entries are the arc multiplicities, including diagonal entries for loops. The sets `kernels r n` enumerate all matrices of total sum $n+r$ satisfying the degree and reachability conditions. An individual entry cannot exceed this total, as proved in `mem_kernels`. The condition $r>0$ excludes the empty graph. The summand `weight` is the inverse product of factorials of all entries. Division by $n!$ appears separately in `mass` and `highMass`.

A mixed vertex has both degrees greater than one. In `Forced G x y`, the only outgoing arc at $x$ is the only incoming arc at $y$. An anchor is a mixed vertex or the tail of such an arc. The predicate `First` selects the least anchor. In `High` this anchor is mixed. In `Low` it is the tail of a forced arc. The map `y.succAbove` embeds the original ordered labels into the new ones by omitting $y$. The definition `expand` transfers the selected row to $y$, retains the old column and inserts the unit entry of the forced arc. The definition `contract` reverses that operation.

## Correspondence

Declarations lie in `KernelParity`. The comparison statements use `KernelParityChallenge`. The [dependencies](paper_routes.tsv) refer to the manuscript labels.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `strong_iff` | Closure under outgoing arcs gives the same criterion as reachability by a finite walk for each ordered pair. |
| Lemma 2 | `bound` | A kernel has order at most $2r$, strictly less if its least anchor is mixed. |
| Lemma 3 | `dichotomy` | The two alternatives at the least anchor exhaust the kernels at positive excess and are disjoint. |
| Lemma 4 | `split_kernel` | Expansion is a kernel of the same excess exactly when the starting matrix is a kernel and the chosen vertex is mixed. |
| Lemma 5 | `split_first` | The inserted pair is forced and the anchor order is preserved. |
| Lemma 6 | `split_weight` | Inserting the label preserves the product of inverse multiplicity factorials. |
| Lemma 7 | `inverse` | Contraction inverts expansion. On a forced arc the reverse composition recovers the matrix. |
| Proposition 8 | `transfer` | Total weight in the low class on $n+1$ labels equals $n+1$ times the high weight on $n$ labels. |
| Theorem 9 | `recurrence` | Division by the label factorial gives the normalized two-term recurrence. |
| Theorem 10 | `factor` | The kernel polynomial evaluated at any rational argument factors by $1+u$. |
| Corollary 11 | `parity` | At every positive excess the normalized alternating sum vanishes. |
| Lemma 12 | `high_exists` | A kernel with least anchor mixed exists at every order from one through $2r-1$. |
| Corollary 13 | `positive` | Every coefficient indexed by $0≤d<2r-1$ is positive. |
| Theorem 14 | `shape` | The kernel substitution equals the proposed expansion for each rational $z$ different from one. |

## Scope of verification

The statement `parity` is the alternating kernel sum on p. 355 of [Janson, Knuth, Łuczak and Pittel](https://arxiv.org/abs/math/9310236). The definitions `s r d` and `series r z` use the quotient coefficients and the finite kernel expression of [Dovgal and coauthors, Lemma 3.12](https://arxiv.org/abs/2009.12127). The manuscript explains suppression and reinsertion of vertices of type $(1,1)$, including the weight for repeated arcs. This identifies `series` with the generating function of all strongly connected multidigraphs of excess $r$.

Lean checks pointwise rational identities. After clearing denominators, agreement at infinitely many rational points implies equality of polynomials, hence equality of the power series at zero. This implication and the [conditional binomial law](paper.pdf#page=5) from simultaneous contraction are manuscript arguments. The [exact tests](../checks/verify.py) enumerate small matrices and compare the expansion with the bivariate formula of Remark 3.13.
