# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/PairedConcor) · [Challenge](../lean/palomar/PairedConcor/Challenge.lean) · [Solution](../lean/palomar/PairedConcor/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Interpretation

The raw matrix has observations in rows. Iteration time zero is its first correlation matrix. The Pearson update centers the columns and takes their normalized Gram matrix. The hypotheses and conclusions about `Valid` ensure positive denominators despite real division being a total operation in Lean. A correlation matrix is positive semidefinite with unit diagonal. The ambient index types are finite. The geometric conclusion includes entrywise convergence and an exponential error bound uniform over the indices of that orbit.

The pairing is a permutation on columns of the first correlation matrix. The proof allows repetitions and does not demand a particular cycle structure. The persistent centering theorem uses an orbit condition. Centering at only the first step does not supply that hypothesis. A finite strict sign test certifies a limit in the paired class, while a failed test at a prescribed time is inconclusive.

The balanced theorem takes a correlation matrix in any order with signs having sum zero. In the signed lower bound $d>0$, the polynomial condition $11d^2+6d\ge1$ means $d\ge(2\sqrt5-3)/11$. The universal one-step bound applies over the larger range $7d^2+10d\ge1$. Order-four examples attain the bound, so no improvement is possible uniformly over the orders. The minimum can decrease below the progress cutoff. This leaves open whether those trajectories eventually reach the prescribed split.

## Comparison targets

The target namespace is `PairedConcorChallenge`. The theorem numbers refer to the draft.

| Result | Declaration | Content |
| --- | --- | --- |
| Theorem 3 | `stationary_iff` | Polynomial characterization of fixed points for cosine iteration |
| Theorem 5 | `cosine_convergence` | Geometric convergence to a stationary correlation matrix |
| Theorem 8 | `cosine_sign` | Finite strict sign criterion in both directions |
| Theorem 9 | `centered_convergence` | Validity, convergence and a Pearson fixed point for persistently centered states |
| Theorem 10 | `paired_convergence` | Validity and geometric convergence from paired first correlations |
| Theorem 11 | `paired_sign` | Pearson sign criterion from the rectangular input |
| Corollary 12 | `paired_blocks` | Opposite partner signs and balance |
| Corollary 13 | `paired_rate` | Explicit signed error bound |
| Proposition 14 | `orthogonal_pairs` | Stationary paired exceptions |
| Theorem 16 | `balanced_step` | Universal lower bound on signed entries |
| Theorem 17 | `balanced_sharp` | Attainment in order four |
| Corollary 18 | `balanced_obstruction` | Possible loss of signed margin |
| Theorem 19 | `balanced_convergence` | Convergence in the strict region |
| Theorem 20 | `balanced_boundary` | Strict progress after two steps and convergence at the endpoint |

The [library audit](../lean/scripts/Audit.lean) also checks the proofs of the supporting claims. Lemmas 1 and 2 use the spectral coordinates of [Spectrum](../lean/PairedConcor/Spectrum.lean). Lemma 4 bounds the remaining potential deficit via a compact subsequence of scalar data, allowing arbitrary choices of eigenvectors. Lemma 6 and Corollary 7 give the signed angle estimate. Lemma 15 controls the projection loss for balanced signs. Its strict clause uses either an overlapping high coordinate or cancellation on opposite signs. The [routes](paper_routes.tsv) record the numbered dependencies in the manuscript proofs.

## Evidence and limits

The [example checker](../checks/correlations.py) uses integer arithmetic for projected boxes and rational arithmetic for the extremizers. The simulations use floating point, including the paired orbit, degenerate data, orthogonal pairs, the cutoff example and a case where Pearson centering decreases the potential. The formal results do not depend on these computations.

The [original](https://doi.org/10.1016/0022-2496%2875%2990028-0) and [Chen, Section 3.2](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A12n11.pdf) set the convergence problem. [Kruskal](https://web.osu.cz/~Zusmanovich/files/kruskal/Binder1.pdf) proposes a local estimate. [Alhajj Hassan, Theorems 1.1 and 1.2](https://arxiv.org/abs/2610.24592v1) gives a corrected local bound and counterexamples. The other global results examined concern [order three](https://arxiv.org/abs/2608.03404v2) and [order four](https://arxiv.org/abs/2612.30911v1). The latter has its own [Lean development](https://github.com/gap-convergence-group/pearson-map-order-four). The bibliographic context is separate from the proofs.

The literature search on 27 December 2026 covered citation links, arXiv, GitHub, Lean community discussions, Palomar and Zenodo metadata through DataCite. The general higher-order statement and the generic size of the exceptional set remain open in this review. The obstruction to carrying the ascent argument over directly is the extra term from the column means. A next case is to bound the motion when those means tend to zero.
