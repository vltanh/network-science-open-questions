# Source interpretation and proof correspondence

[Turán’s 1941 article](https://real-j.mtak.hu/7297/) poses the finite selection question in §I on p. 441. A chosen four-set must lie inside the target set. Thus the corresponding four-uniform hypergraph has independence number less than the target size. For $n=7m+3$ and $k=4m+3$, its minimum transversal size must be at least $3m+1$.

## Formal scope

The [definitions](../lean/FourSets/Defs.lean) use finite sets of natural-number labels. Every finite order is represented, and the theorem applies to every ground set of that order. An edge family is a set, so repeating an edge has no effect. Ground sets may have isolated vertices. The predicates allow the empty family. A transversal may include labels outside the ground set, since intersection with the ground set preserves coverage and never increases size.

The lower bound and exact value have one named mathematical hypothesis, `HenningYeo`. It is the specialization of [Henning and Yeo, Theorem 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i3p50/pdf/#page=4) to subcubic families of triples and four-sets with at most two triples. The external theorem and its specialization in §2 of the [draft](paper.pdf) are supplied in prose. Lean starts from the specialization. It counts each edge twice in the scaled bound and each triple once more. When there are no triples this reduces to the four-uniform inequality in their Theorem 4.

Their Definitions 1 and 2 allow a correction for bad components and vertex-disjoint bad subhypergraphs meeting exactly one additional edge. A bad subhypergraph in this specialization must use both triples, so the latter correction is at most one and disappears by parity. A bad component has disjoint pairs $P,Q$ and another point $u$, with edges $P\cup Q$, $P\cup\{u\}$ and $Q\cup\{u\}$. In Lean this component is the result of erasing any fresh label $z$ from the triangle on $P,Q,\{u,z\}$.

## Manuscript and Lean

The [metadata](../lean/palomar/FourSets/formalization.yaml) identifies the [Solution](../lean/palomar/FourSets/Solution.lean) targets.

| Manuscript | Lean proof |
|:---|:---|
| §1 | `transversal_iff` in [Basic](../lean/FourSets/Basic.lean) converts containment into a lower bound on transversals. `upper` in [Upper](../lean/FourSets/Upper.lean) constructs complete five-point blocks and Fano line complements by relabeling. Kernel reduction checks the finite blocks. |
| Lemma 2 | `equality_piece` in [Subcubic](../lean/FourSets/Subcubic.lean) shrinks the incident edges at a low-degree vertex. The degree bound and the impossibility of the numerical branch of `HenningYeo` force the exceptional component. |
| Lemma 3 | [Tiles](../lean/FourSets/Tiles.lean) represents a choice on disjoint triangles and free four-point blocks. [Three](../lean/FourSets/Three.lean) proves the selection facts for small requests. `requests` in [Requests](../lean/FourSets/Requests.lean) adds one free triple. A choice on triangles is expressed by coverage within the minimum budget. The triple meeting the free block is named first. |
| §4.1 | [Peeling](../lean/FourSets/Peeling.lean) derives the possible terminal sizes. [Nine](../lean/FourSets/Nine.lean) classifies the requests on the remaining single edges. [Full](../lean/FourSets/Full.lean) shows that the free triple would contribute too much degree deficit. |
| §4.2 | [Swap](../lean/FourSets/Swap.lean) exchanges a selected point with a marked one. [Neighbors](../lean/FourSets/Neighbors.lean) gives uniqueness of the edge to each neighbor and closure of the marked set. [Large](../lean/FourSets/Large.lean) proves the size contradiction by applying the numerical bound separately to the marked set and its complement. |
| Appendix A | [Packing](../lean/FourSets/Packing.lean), [Incidences](../lean/FourSets/Incidences.lean) and [Components](../lean/FourSets/Components.lean) prove `chvatal_mcdiarmid` and `henning_lowenstein` by pairing intersecting edges. These proofs are independent of `HenningYeo`. |
| Theorem 1 | `lower` and `exact_value` in [Main](../lean/FourSets/Main.lean) combine the deductions with the matching proof and the upper construction. Both state `HenningYeo` explicitly. |

The combined formula for the full interval in §1 uses the published cases of Sidorenko. The comparator covers the exceptional family. [Replay](../checks/replay.py) checks the exported declarations and the audit in [Audit.lean](../lean/scripts/Audit.lean) checks that the proof library depends only on the permitted axioms.

## Literature

[Sidorenko, §8 and Proposition 8.1](https://arxiv.org/pdf/2009.12955v2#page=15) gives $7m+2$ and $7m+3$ as consecutive bounds and records equality with the upper value for $m=1,2$. The seven-point block in the disjoint union is the four-uniform family from §2 with parameters $(7,5,4)$. The exceptional display in the author’s version prints $(7,4,3)$ in this summand.

The argument builds on [Chvátal and McDiarmid](https://doi.org/10.1007/BF01191201), [Henning and Löwenstein, Theorem 2.1(b)](https://doi.org/10.2478/s11533-012-0023-9) and [Henning and Yeo, Theorems 3 and 4](https://doi.org/10.37236/5304). [Campbell’s connected transversal bound](https://arxiv.org/abs/2612.09852) has a different scope. The December 2026 search covered the original text, publications citing Sidorenko and the transversal bounds, covering designs, arXiv, GitHub, Palomar and Zenodo. It located no general determination of this exceptional family.

The fixed-target questions remain separate. In particular the parameter $k=4$ with triples selected on arbitrarily large sets is the tetrahedron problem.
