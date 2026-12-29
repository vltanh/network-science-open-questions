# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/LabelShift/Challenge.lean) · [Solution](../lean/palomar/LabelShift/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The exchange family `Moves` uses involutions with an invariant count in {0,1,2}. A letter at count zero fixes that state. A site transposition on a placement of distinct labels is such a letter with the number of occupied endpoints as count. The quadratic forms use counting measure. The input `Level Q N i v` supplies subspaces above and below the zero-based generalized spectral value v.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `split` | Exact ordinary and extra occupied-edge decomposition. |
| Lemma 2 | `collision` | Exchange energy compared with the stated collision cost. |
| Lemma 3 | `congestion` | Permuted telescoping certificate and letter loads. |
| Lemma 4 | `content` | Content inequality for integral diagrams, including odd order. |
| Theorem 5 | `universal` | Sharp comparison coefficient on a diagram given a tensor energy cap. |
| Lemma 6 | `tight` | Two-row scalar identity at the extremal index. |
| Theorem 7 | `lower` | Lower ordered comparison for a shift and positive mass. |
| Theorem 8 | `upper` | Upper ordered comparison for a shift and positive mass. |
| Lemma 9 | `homogeneous` | Exact shifted and scaled spectral levels. |
| Lemma 10 | `obstruction` | Signed path inequality with pointwise coverage. |

The formal proofs establish all numbered statements. In Theorem 5 the independent-coordinate bound is an explicit hypothesis. In Theorems 7 and 8 the ordinary form order, spectral levels and mass positivity are inputs. Lemmas 3 and 10 use telescoping identities as inputs.

The following steps are arguments of the manuscript outside the kernel comparison.

* Identifying the chain, its mass and state space, the zero extension to independent coordinates, and the complete-graph representation theory.
* Applying the comparison on all irreducible components, constructing the matching witness, sorting shifted local spectra and evaluating the regular gap.
* Constructing the endpoint exchange words, verifying their coverage and deducing periodicity from parity.

The numerical and combinatorial [checks](../checks/levels.py) exercise the applications on small graphs. The preprints discussed in Section 2 supply separate estimates. The path comparison does not use them.
