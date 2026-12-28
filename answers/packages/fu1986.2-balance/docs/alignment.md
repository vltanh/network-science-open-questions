# Formal statements and scope

[Manuscript](paper.pdf) · [Definitions](../lean/ReplicaBalance/Defs.lean) · [Challenge](../lean/palomar/ReplicaBalance/Challenge.lean) · [Solution](../lean/palomar/ReplicaBalance/Solution.lean)

## Objects and quantifiers

The [question](https://doi.org/10.1088/0305-4470/19/9/033) concerns the leading term in the replica trace of equation (4.2) and its thermodynamic interpretation for dense random bisection. The rows are replicas, indexed by $\{1,\ldots,k\}$, and the columns are sites, indexed by $\{1,\ldots,N\}$ with $N=2m$. Lean uses zero-based finite sets. `Spin n` represents sign vectors by Boolean functions. A true bit denotes a negative sign. The map `vec` gives integer coordinates, `flip` negates every sign, and `gauge` multiplies vectors coordinatewise.

For the column argument, `restricted n w` sums products over ordered lists of $n$ columns with vector sum zero. The full trace `full n w` is the $n$th power of the sum of the real weights. The theorem for arbitrary even weights includes signed weights. For the quadratic exponential `site Q`, the unrestricted real matrix $Q$ in Theorem 7 includes the upper triangular convention of (4.2). The number of replicas and the number of sites may each be zero. For a pressure per site per replica, both must be positive.

For the row argument, `balanced` means that twice the cardinality of the negative set is the length, and `central m` is $c_{2m}$. The channel is uniform on balanced outputs whose negative sets are comparable by inclusion with the input set. The operator `smooth H` is $TH$, `partition H` is the full exponential sum and `sectionSum H θ` sums the gauged exponential over balanced spins. The average `avg` is uniform over all signs. The scalar and pressure estimates require $m>0$.

## Correspondence

Declarations lie in `ReplicaBalance`. The comparison statements use `ReplicaBalanceChallenge`. The [dependencies](paper_routes.tsv) refer to the manuscript labels.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `collision` | The constant coefficient of a symmetric group ring square is nonnegative. |
| Lemma 2 | `comparison` | Equality of the initial mixed coefficients implies the extremal comparison in even degree. |
| Lemma 3 | `trace_ct` | The zero coefficient of an inventory power is the restricted trace. |
| Lemma 4 | `count_balanced` | The balanced layer has central binomial size. |
| Lemma 5 | `uniform` | The relative factor for constant column weights is the central probability raised to the row count. |
| Theorem 6 | `extremal` | The independent baseline bounds the restricted trace from below for arbitrary centrally symmetric real weights. |
| Theorem 7 | `replica` | For every real interaction matrix the log trace loss is between zero and the row count times log(N+1). |
| Lemma 8 | `transport` | Uniform nearest-layer transport has unit row sums and sends the uniform input to uniform balanced output. |
| Lemma 9 | `contraction` | A common scalar multiplies every quadratic with zero diagonal under averaging of channel flips. |
| Theorem 10 | `gauge_bound` | The gauge average of the log restricted partition function lies between normalized smoothed and full log sums for every energy. |
| Theorem 11 | `pressure` | For any quadratic with zero diagonal bounded above by a nonnegative M, the normalized gauge deficit D satisfies D ≥ 0 and N D² ≤ 4 M². |

## Scope

Lemma 2 takes the initial coefficient equality as an explicit hypothesis, with natural subtraction in the exponent $2m-1$. At $m=0$ the conclusion is unconditional and follows from the zeroth powers. Theorem 6 establishes the initial equality when needed by reflecting coordinates. Theorem 7 bounds the unnormalized log loss before Gaussian integration. Theorem 10 takes an arbitrary real energy on the finite spin cube. Theorem 11 applies to all real quadratic arrays with zero diagonal and any nonnegative upper bound, including the scaled coupling in the paper.

The sharp upper fraction from a single row, Gaussian integral, Fourier asymptotic, thermodynamic applications and probabilistic estimates are manuscript arguments. These include real moments, comparison of the Bernoulli and Gaussian disorders, concentration, ground states and the Lipschitz overlap perturbation. The comparison does not establish equality of the overlap laws or an analytic continuation of integer replicas.
