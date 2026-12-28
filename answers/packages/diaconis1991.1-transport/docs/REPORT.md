# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/StopRoutes) · [Challenge](../lean/palomar/StopRoutes/Challenge.lean) · [Solution](../lean/palomar/StopRoutes/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Occupations and metrics

For a transition matrix $P$, stationary row $p$ and Green matrix $Z$, the structure `Kernel` uses the identity $(I-P)Z=I-\Pi$. The structure `Starts` uses centered rows $G_i$ satisfying $G_i(I-P)=\sigma_i-p$. Both hold with $G_i=\sigma_i Z$. Entries of `Exit` represent nonnegative expected visits strictly before stopping, with balance $v(I-P)=\sigma-\mu$. The common law theorem takes an attained column envelope, available for every finite nonempty set of starts.

The metric may vanish between distinct states. An ordered edge carries weight $Q_{xy}=p_xP_{xy}$. The Poincaré hypothesis uses half the directed energy of a scalar function. The resulting metric comparison uses the full directed energy.

## Correspondence

The [audit](../lean/scripts/Audit.lean) checks the library and Solution. Comparator declarations are in the StopRoutesChallenge namespace.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 1 | `commonLaw` | Find the least common exit mass bound for a family of starting laws. |
| Theorem 2 | `pairLaw` | Evaluate this minimum for two states using the absolute Green row difference. |
| Theorem 3 | `resetLaw` | Identify stationary exit minima, all-state common cost and pair upper bound. |
| Theorem 4 | `coupled` | Bound the Green distance by the mass of a coupled occupation array. |
| Lemma 5 | `oscillation` | Bound the inverse gap from a normalized eigenfunction identity. |
| Theorem 6 | `gradient` | Compute the divergence and relative directed load of the positive current. |
| Lemma 7 | `firstMoment` | Control mean pair distance by the directed edge loads. |
| Lemma 8 | `tensor` | Apply a scalar Poincaré bound to metric variance under two independent draws. |
| Theorem 9 | `transport` | Multiply metric energy by the sum of a scalar Poincaré bound and the mean squared pair cost. |
| Lemma 10 | `substitute` | Substitute any off-diagonal bounds on pair costs. |
| Theorem 11 | `resistance` | Use disjoint reverse pairs and a local resistance bound to control directed cost. |
| Lemma 12 | `lengthCost` | Convert an arcwise comparison of lengths into a comparison of directed costs. |

## Verification boundary

The realization of balance equations by randomized stopping rules, identification of the Green matrix and spectral input, coupled visit identities and limiting arguments are proved in the manuscript. The Lean inequalities take the stated finite inputs. Arc costs take a usage predicate for a fixed directed edge, with disjoint reversed pairs for the resistance bound.

The path decomposition, interpretation of the optimized norm, dual absorption and coupling constructions, the universal reverse estimate, the examples and sharpness claims are manuscript arguments. The [exact tests](../checks/transport.py) check transient kernels, occupation identities, independent coupling up to meeting, deterministic costs and the example families. They include periodic and holding chains, pseudometrics that identify points and the matrix walk over the field of order two.

## Background

[Lovász and Winkler, Theorem 1.3](https://doi.org/10.1017/S0963548397003349) identify the all-state forget time with the reverse reset time. [Aldous and Fill, Lemma 4.21](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf) compute absolute gradient loads. [Kahale, Theorem 4.2](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/abstracts/1995/95-41.html) identifies the optimal fractional incidence norm with a metric expression. [Jerison, Proposition 3.1 and Theorem 1.4](https://arxiv.org/abs/1310.8021) gives the spectral dual used for the reverse comparison. The [manuscript](paper.pdf) includes its positivity argument and treats periodicity separately.
