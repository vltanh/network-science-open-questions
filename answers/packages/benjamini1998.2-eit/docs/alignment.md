# Lean formalization

[Paper](paper.pdf) · [Definitions](../lean/StarGap/Defs.lean) · [Challenge](../lean/palomar/StarGap/Challenge.lean) · [Solution](../lean/palomar/StarGap/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Results in the introduction

| Result | Proof | Lean declarations and scope |
| --- | --- | --- |
| Main theorem, lattice gap | Section 2 | `latticeGap` gives the strict lower bound under the critical probability hypotheses. The upper bound below one comes from Benjamini, Pemantle and Peres. |
| Theorem A, signed weights | Section 3 | `signedTransfer` covers finite comparisons. `threeSigned` and `threeGap` give the finite signed estimate and the intersection bound in dimension three. |
| Theorem B, high dimensions | Section 4 | `squareMass` and `blockMoment` give the weighted count and the finite moment bound under the respective geometric and transition estimates. |
| Theorem C, transitive graphs | Section 5 | `cycleVariation` treats an isolated cycle under finite path hypotheses. The classification uses the block argument in the paper. |

## Thresholds

`StarGap.pBond N` is the infimum over $r\in(0,1)$ for which a single $\epsilon>0$ bounds every finite-region connection probability from below. The default is one. The bipartite cover uses two copies of an additive abelian group. Black $x$ is adjacent to white $x+a$ for $a\in N$. A region lists black vertices excluding the black root. Independent source and exit bonds are included in `regionProb`. A successful connection reaches a black vertex other than the root outside the region. Section 2.8 identifies this definition with the ordinary bond threshold by exhaustion. With signed coordinate directions, the root component is the nearest-neighbor lattice via the parity of the coordinate sum.

`StarGap.pEIT N` takes the infimum over $0<\theta<1$ with an exponential intersection bound for a measurable sampler, with the same default. The event `shared X k` has a witness set of $k$ or more distinct common unoriented edges. The probability is under the product of the sampler's law with itself. Each path starts at zero, has steps in $N$ and leaves every finite set at least once. A path with infinite range may return infinitely often to a vertex. Every path tending to infinity has infinite range, so the lower bound for the formal infimum gives a lower bound for the infimum in the question. At each time only finitely many locations are possible. Measurability of the individual coordinate fibers therefore suffices.

## Lattice proof

All names in the table belong to `StarGap`. The compared names belong to `StarGapChallenge`.

| Paper | Proof | Content |
| --- | --- | --- |
| Theorem 7, strict lower bound | [PathLaw](../lean/StarGap/PathLaw.lean) | `latticeGap` proves $p_c<p_{\mathrm{EIT}}$ given $0<p_c<1$ and $d\ge2$. `criticalGap` gives the comparison for finite symmetric generating sets of size at least four admitting the stated bipartition. |
| Proposition 6, explicit bound | [Three](../lean/StarGap/Three.lean) | `threeGap` assumes $1/5\le p_c\le1/2$ and proves $p_c+10^{-6}\le p_{\mathrm{EIT}}$. `threeSigned` gives the signed estimate for every admissible finite region and every $p\in[1/5,1/2]$. |
| Section 2.8, path reduction | [Thinning](../lean/StarGap/Thinning.lean), [PathLaw](../lean/StarGap/PathLaw.lean) | `pathCrosses` proves crossing by propagation along the path. `thinTrace` selects at most a pair at each star while maintaining crossing. `trace_shared` uses the coloring to prevent duplicate edge counts. `traceLaw` transfers the independent tail estimate by a finite measurable partition. |
| Proposition 4 and equation (7) | [Reach](../lean/StarGap/Reach.lean), [Product](../lean/StarGap/Product.lean), [Bounds](../lean/StarGap/Bounds.lean), [Square](../lean/StarGap/Square.lean), [Terminals](../lean/StarGap/Terminals.lean) | `squareGap` chooses parameters uniformly over all such finite systems. `restoreTerminals` pays the factor $r^2$. `cayleyGap` and `cayleyTailGap` give the signed and probability statements. The latter takes subcritical exhaustion as a hypothesis. `subcritical_region` derives it from the infimum defining `pBond`. |
| Lemmas 1 and 2 | [Atom](../lean/StarGap/Atom.lean), [Pairs](../lean/StarGap/Pairs.lean), [Quantitative](../lean/StarGap/Quantitative.lean) | `starGram` gives the mixed moments and `starDelta` computes the event mass change. `starLoss` and `constantDelta` use the stated pair multiplicities. `pairIncrease` bounds the independent cost by thinning open ports. |
| Lemma 3 and equation (1) | [Signed](../lean/StarGap/Signed.lean) | `signedTransfer` proves the signed transfer for finite laws by expanding the product over shared pieces into nonnegative quadratic forms. This implements the correction by independent Bernoulli factors. |
| Section 3.2 | [Pairs](../lean/StarGap/Pairs.lean), [SixLocal](../lean/StarGap/SixLocal.lean), [Marked](../lean/StarGap/Marked.lean), [SixSwitch](../lean/StarGap/SixSwitch.lean) | `localRepair` bounds the weighted preimages of a change adding at most two specified ports. `Comparable.marked` sums over eligible choices. `sixSwitch` proves the comparison with the stated millionth shift. |
| Section 2.5 | [Stars](../lean/StarGap/Stars.lean), [Compare](../lean/StarGap/Compare.lean), [Second](../lean/StarGap/Second.lean), [Gap](../lean/StarGap/Gap.lean) | Parity atom, cylinder and connection formulas, weighted switch and moment estimates for nonnegative mixtures. |

The lower bound $p_c\ge1/(2d-1)$ follows from counting nonbacktracking paths. The upper bound $p_c\le1/2$ follows by restricting to a coordinate plane and applying the [Harris–Kesten theorem](https://arxiv.org/abs/math/0410359). These classical estimates supply the numerical inputs to the threshold theorems.

## Other arguments

| Paper | Formal content | Mathematical arguments in the text |
| --- | --- | --- |
| Theorem 5 | The finite transfer and bipartite square criterion above, with arbitrarily signed weights and extra edge sets. | Detours in general graphs, the division into degree-two chains, the sphere version of the signed threshold and its asymptotics. |
| Section 4.3 and Lemma 9 | [Quantitative](../lean/StarGap/Quantitative.lean) proves `connectedLinks` for the local gain, `conditionalProduct` for mixed moments after an initial exposure and `squareMass` for the count given the preimage bound. | The geometric repair with label changes, bounds on the affected exterior factors and the resulting high-dimensional estimate. |
| Theorem 8 and Sections 4.4 and 4.5 | [Contacts](../lean/StarGap/Contacts.lean) normalizes the finite law of good blocks and accepted bridges. `contactExpansion`, `rowSeries`, `blockMoment` and `rowContraction` give the finite intersection estimate given positive acceptance, the mark description, the joint mark bound and the transition row bounds. | Construction of the good event, displacement and Fourier estimates, bounds on prescribed lists and transition rows, charging the bad vertices and passage to infinite paths. |
| Theorem 15 | [Cycle](../lean/StarGap/Cycle.lean) proves `parityCover` and `cycleVariation` for finite laws satisfying the stated path and arc conditions. | Graph block structure, the spectral radius comparison, exponential tails in infinite blocks and the classification. |

The [dependency map](paper_routes.tsv) is the output of the local [audit](../lean/scripts/Audit.lean) with a header and empty trailing fields omitted. An edge in the map records a proof dependency through library declarations up to the next compared statement. The audit also checks every imported project definition and theorem in the solution library for nonstandard axioms.
