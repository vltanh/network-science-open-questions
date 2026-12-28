# Formal scope

The [manuscript](paper.pdf) treats the union of independent uniform full cycles. The [Challenge](../lean/palomar/CycleTrace/Challenge.lean) states estimates on arbitrary data. The [proof routes](paper_routes.tsv) give the dependencies among numbered results.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `comparison` | Use the maximum ratio of positive functions for spectral comparison. |
| Lemma 2 | `degreeBound` | A bound on adjacent successor counts controls the positive eigenvalue. |
| Lemma 3 | `powerTail` | Bound shifted series tails with polynomial weights. |
| Lemma 4 | `radial` | Control the radial recurrence by its exponential supersolution. |
| Lemma 5 | `mesh` | Use reciprocal samples and a Lipschitz estimate to bound the maximum. |
| Lemma 6 | `projection` | Sum the directed eigenvector relations to obtain the vertex equation. |
| Lemma 7 | `push` | Bound contributions over a partial matching by fiber norms. |
| Lemma 8 | `geometric` | Combine the bulk and rare-event inequalities for a common lower bound. |
| Lemma 9 | `balance` | Rearrange a geometric mean inequality at the balancing length. |
| Lemma 10 | `isolate` | Separate a coefficient by positive integer samples. |
| Lemma 11 | `integerSample` | Choose the scaling integer with controlled overshoot. |
| Lemma 12 | `sampling` | An aggregate estimate bounds every Taylor coefficient at its own exponent. |
| Lemma 13 | `absorb` | An admissible monomial is bounded by the sum of the error scales. |
| Theorem 14 | `criterion` | Equivalence of the aggregate and rate tests under the stated hypotheses. |
| Lemma 15 | `obstruction` | A violating dipole index exists for every d at least 93. |
| Theorem 16 | `threshold` | Derive the exact numerical cutoff from upper and lower radius bounds. |
| Theorem 17 | `cutoff` | Combine the rate test with the numerical criterion at order d plus one. |

## Hypotheses

The scaled array $T(n,k)=n^r(F_n(k)-C_k)$ uses the expected full fixed-point count $F_n(k)$ and the number $C_k$ of reduced words. A specified vertex contributes $F_n(k)/n$. At index $i$, $A_i(k)$ is the Taylor coefficient of $F_n(k)-C_k$ at inverse size zero. The radius $\mu_i$ is a maximum over all feasible graphs of excess **at most** $i$.

The predicate `Expansion` bounds the error after subtracting $\sum_{i<r} A_i(k)n^{r-i}$ from $T(n,k)$. The test `Fits` allows a polynomial in $k$ times $q^k+n^r s^k$, with $s^2=q$. The predicate `Detects` asserts that a common bound through index $i$ of the form $|A_j(k)|^{2r}\le C k^h x^k$ with $x\ge q^r$ forces $\mu_i^{2r}\le x$. In Theorem 14 this and the corresponding coefficient upper bounds are hypotheses. Theorem 17 requires the additional radius inequalities of Theorem 16.

Lean proves the numbered statements. The graph search, exposure counts, growth bounds, smooth test construction, detection of tangles, derivation of the hypotheses for the full cycle model, asymptotic order, error at index zero and even-moment optimum use arguments in the manuscript. There is no end-to-end Lean proof of the main graph result.

## Finite checks

The [program](../checks/cycles.py) enumerates small families of actual cycles, fixing one cycle by conjugation. It compares direct evaluation of reduced and cyclically reduced words with the trajectory formula that contracts exposed paths. It computes adjacency powers separately and checks the radial reduction. It expands the trajectory terms at infinity and checks the cycle divisor sum and the conjugating-tail calculation.

The program tests shortening words while preserving their end data. It checks the small-degree weight bounds and nonbacktracking growth on the parallel-edge paths and dipoles. Integer comparisons check strict slack at the order $d+1$ up to $d=92$, and the explicit obstructions from $d=93$ through $d=2048$. At $d=93$ the dipole indices $34,35,36$ violate the test. Lemma 15 treats every $d\ge93$.

## Prior work

[Friedman, Kahn and Szemerédi](https://doi.org/10.1145/73007.73063) and [Friedman's longer paper](https://www.cs.ubc.ca/~jf/pubs/web_stuff/iseigen.pdf) give the expansion and pose the question. Theorem 2.18 of the longer version gives the simplified error. The literal absolute bound with a constant length factor at index zero would fail by the conjugate-square contribution.

[Friedman's memoir](https://arxiv.org/abs/cs/0405020) proves Alon's spectral bound here by selective traces. Friedman and Kohler treat [fixed walk types](https://arxiv.org/abs/1911.05705), [the cyclic model](https://arxiv.org/abs/1911.06620) and [matching probabilities near the spectral edge](https://arxiv.org/abs/1911.05775). Their Article VI, footnote 4 discusses the strict threshold for two generators. [Chen, Garza-Vargas, Tropp and van Handel](https://doi.org/10.4007/annals.2026.203.2.4) prove the staircase theorem for unrestricted uniform permutations. The manuscript applies their smooth test method to full cycles. [Parraud's preprint](https://arxiv.org/abs/2612.40313) concerns independent Haar permutations. Priority for the full cycle criterion and threshold formulas remains open to review.
