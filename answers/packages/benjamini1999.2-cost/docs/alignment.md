# Formal correspondence

[Manuscript](paper.pdf) · [Companion](virtual.pdf) · [Challenge](../lean/palomar/FiberBound/Challenge.lean) · [Solution](../lean/palomar/FiberBound/Solution.lean) · [Proof dependencies](paper_routes.tsv) · [Metadata](../lean/palomar/FiberBound/formalization.yaml)

## Model

The [Cayley chart](../lean/FiberBound/TreeDefs.lean) is a bijection $e:G\to V$. The predicate `cayley R e S` requires a finite symmetric generating set omitting the identity and $R(e(g),e(h))$ exactly when $g^{-1}h\in S$. Left multiplication induces `move e`. An element of `finiteScores R` is an average induced degree over a nonempty finite vertex set. The [boundary ratios](../lean/FiberBound/BondDefs.lean) count each edge leaving that set once. Nonamenability is expressed by $a<|S|$.

An element of [`bondScores R e S`](../lean/FiberBound/BondDefs.lean) is the expected degree at $e(1)$ of a measurable random symmetric subrelation of $R$ with finite connected components. In [`lawScores R e`](../lean/FiberBound/TreeDefs.lean) each outcome partitions the vertex set into finite cells, and all internal edges count. Both definitions quantify over probability spaces with a measure-preserving measurable equivalence for each group element, transporting the edge or partition coordinates. This implies invariance in distribution. An invariant distribution on the canonical coordinate space admits these equivalences by translation. The manuscript explains restriction to the invariant conull subspace with finite components and measurability of the finite cluster coordinates. No connectedness of a partition cell is required.

[`completion`](../lean/FiberBound/Components.lean) gives inclusion of partition scores in bond scores and domination of every bond score by a partition score. The propositions giving bounds use the partition formulation when convenient. The direct statements `degreeFour`, `bondThreshold` and `bondRegion` use bond scores. Thresholds are least upper bounds. A strict improvement of every finite-cluster law excludes attainment on infinite graphs. The limit region quantifies over every positive error and every lower bound on the degree.

The tree construction uses a free product of involutions indexed by $H$. A vertex consists of a tree element and a label in $H$. A compatible `presentation` is a Cayley chart whose left translations include all right translations of the tree. [`cayleyModel`](../lean/FiberBound/Cayley.lean) constructs such a chart by a semidirect product. The manuscript identifies this group with $H*C_2$. The [local budgets](../lean/FiberBound/Defs.lean) use a charge $u$ on a tree edge when the whole parent port is in the parent piece. The [flag graph](../lean/FiberBound/FlagDefs.lean) uses permutations to select subsets of a fixed size. The [mixed construction](../lean/FiberBound/Coordinates.lean) realizes directions with different supports using coordinates indexed by pairs.

## Main manuscript

The entries link to proofs in namespace `FiberBound`. The corresponding `FiberBoundChallenge` declarations use the same names.

| Paper | Lean | Meaning |
| --- | --- | --- |
| Equation (1) | [`isoperimetry`](../lean/FiberBound/Components.lean) | The finite-score supremum and edge-boundary infimum sum to the degree. |
| Theorem 1 | [`degreeFour`](../lean/FiberBound/Four.lean) | A Cayley graph of degree four has bond threshold 28/9 and finite-set threshold 16/5. |
| Theorem 2 | [`bondRegion`](../lean/FiberBound/Threshold.lean) | The normalized limit region for invariant open-bond laws with finite clusters. |
| Theorem 2, partition formulation | [`closedRegion`](../lean/FiberBound/Region.lean) | The equivalent limit region using finite-cell laws. |
| Theorem 3 | [`universal`](../lean/FiberBound/Universal.lean) | Universal comparison, ratio bound and normalized discrepancy bound. |
| Theorem 4 | [`strictBound`](../lean/FiberBound/Strict.lean) | The lower curve and discrepancy bound are strict at each nonamenable graph. |
| Theorems 3 and 4, bond formulation | [`bondThreshold`](../lean/FiberBound/Threshold.lean) | The direct bond threshold, its nonattainment and its finite-degree improvement. |
| Corollary 5 | [`sharpFactor`](../lean/FiberBound/Family.lean) | Ratios approach one half along nonamenable Cayley graphs. |
| Corollary 6 | [`sharpDiscrepancy`](../lean/FiberBound/Envelope.lean) | The normalized discrepancy approaches its universal upper bound. |
| Lemma 7 | [`completion`](../lean/FiberBound/Components.lean) | Completing cells and taking finite connected components preserve the supremum. |
| Equation (2) | [`transport`](../lean/FiberBound/Extremes.lean) | Inversion interchanges sent and received mass. |
| Proposition 8 | [`translateBound`](../lean/FiberBound/Sampling.lean) | Minimum-priority translates give an invariant partition from a finite score. |
| Proposition 9 | [`isolatedBound`](../lean/FiberBound/Strict.lean) | Independent marks reassign isolated vertices and yield a quantitative gain. |
| Proposition 10 | [`nonattainment`](../lean/FiberBound/Merging.lean) | Some invariant finite-cluster law strictly improves any given one on an infinite graph. |
| Theorem 11 | [`strictGap`](../lean/FiberBound/Main.lean) | Complement ports give a strict gap and periodic partitions approach the threshold. |
| Lemma 12 | [`cayleyModel`](../lean/FiberBound/Cayley.lean) | The complement ports admit a Cayley presentation containing the tree shifts. |
| Lemma 13 | [`piece`](../lean/FiberBound/Piece.lean) | Local edge charges are bounded by the piece budget and are strict at zero input. |
| Equation (3) | [`projected`](../lean/FiberBound/Sum.lean) | Cancel outgoing and incoming charges over the occupied tree. |
| Proposition 14 | [`finiteThreshold`](../lean/FiberBound/Balls.lean) | Fully branched balls with partial leaf fibers give the finite supremum. |
| Equation (4) | [`singleBudget`](../lean/FiberBound/Sum.lean) | The single-set budget is bounded by the target rate times the piece size. |
| Equation (5) | [`singleBall`](../lean/FiberBound/Sum.lean) | The ball edge counts converge to the claimed density. |
| Equation (6) | [`partition`](../lean/FiberBound/Extremes.lean) | Total piece budget for every partition of a fiber. |
| Proposition 15 | [`invariantUpper`](../lean/FiberBound/InvBound.lean) | Averaging the packed budget gives a strict bound on every invariant partition law. |
| Equation (7) | [`periodicInvariant`](../lean/FiberBound/Periods.lean) | Periodic means are invariant finite-cell means. |
| Proposition 16 | [`periodicConstruction`](../lean/FiberBound/Cover.lean) | Involutions on a finite state space orient and cut the active lines periodically. |
| Equation (8) | [`cuts`](../lean/FiberBound/Extremes.lean) | The degree contribution for a general cut fraction. |
| Equation (9) | [`separation`](../lean/FiberBound/Extremes.lean) | The threshold gap and the edge-isoperimetric constant are positive. |
| Lemma 17 | [`selector`](../lean/FiberBound/Threshold.lean) | Selectors on independent uniform flags agree at most at the mean Jaccard rate. |
| Theorem 18 | [`flagFamily`](../lean/FiberBound/Family.lean) | The flag Cayley graph has the stated degree and bounds on both thresholds. |
| Equation (12) | [`additiveExamples`](../lean/FiberBound/Family.lean) | The single-label construction approaches discrepancy one sixth of the degree. |
| Theorem 19 | [`sharpEnvelope`](../lean/FiberBound/Envelope.lean) | The mixed construction approaches the lower curve at any interior abscissa. |
| Equation (17) | [`envelopeEstimate`](../lean/FiberBound/Threshold.lean) | Finite parameters give explicit errors at arbitrarily large degrees. |

## Proof details

[Transport](../lean/FiberBound/Transport.lean) passes from sums of degrees on individual cells to expectations in arbitrary measurable partition laws. [Transfer](../lean/FiberBound/Transfer.lean) applies the same argument to bounds summed by fiber. In [Merging](../lean/FiberBound/Merging.lean), a positive-probability pair of adjacent cells of fixed union leads to an invariant strict improvement. The separate [isolation argument](../lean/FiberBound/TransferGain.lean) reassigns only vertices without internal edges. [Strict comparison](../lean/FiberBound/Strict.lean) fixes the free parameter at $\log(2d)/(1-a/d)$ before taking the supremum.

The intermediate equations on flags occur in the following proofs.

| Paper | Formal proof |
| --- | --- |
| (10) | [Moments](../lean/FiberBound/Moments.lean) computes the first and second factorial moments and bounds the variance for a fixed initial flag. |
| (11) | [Charges](../lean/FiberBound/Charges.lean) proves `Incidence.cell_bound` by summation over directed arcs. |
| (13), (14) | [Stars](../lean/FiberBound/Stars.lean) gives `Layer.regular` and `Layer.star_bound`. |
| (15) | [Prices](../lean/FiberBound/Prices.lean) proves `Layer.law_bound` for a common bound on the success probabilities of all assignments. |
| (16) | [Selection](../lean/FiberBound/Selection.lean) bounds the errors outside the exposed set. [Ideal](../lean/FiberBound/Ideal.lean) bounds selector agreement under a random relabeling. [Dispersion](../lean/FiberBound/Dispersion.lean) averages these estimates using the overlap variance. |

[Copies](../lean/FiberBound/Copies.lean) gives integer multiplicities for prescribed mixing weights. [Clique](../lean/FiberBound/Clique.lean) and [ProductLaws](../lean/FiberBound/ProductLaws.lean) compute the effect of a Cartesian product with a complete graph. [Segments](../lean/FiberBound/Segments.lean) handles the endpoints and interpolation. The literature comparison, including the identification with invariant isoperimetry on unimodular networks, is in the manuscript.

## Virtually free groups

The [companion manuscript](virtual.pdf) uses the same probability model. The [free coordinates](../lean/FiberBound/VDefs.lean) are $(x,h)\longleftrightarrow u(x^{-1})g_h$. The theorem `virtuallyFree` takes a homomorphism $u$ and representatives $g_h$ for which $(x,h)\mapsto u(x)g_h$ is bijective. The local statements require only a Cayley chart in which every right shift $x\mapsto xz$ is a left translation. They include the trivial free group. The model for `periodic` is a nonempty finite uniform list of finite-cell partitions permuted by the translations. A list may contain several orbits.

[Potential inequalities](../lean/FiberBound/VDefs.lean) use arbitrarily large finite sets through legal assignments of finite support. [Grafting](../lean/FiberBound/VGraft.lean) permits independent child restrictions. [Cone returns](../lean/FiberBound/VReturns.lean) prove necessity by taking bounded suprema. [Affine elimination](../lean/FiberBound/VPoly.lean) gives rational feasible points and rational optima for bounded linear objectives.

[Tags](../lean/FiberBound/VTags.lean) permit arrows to unmatched labels. Free shifts admit [equivariant roots](../lean/FiberBound/VAnchor.lean) of every finite cell. The converse uses [integer multiplicities](../lean/FiberBound/VCopies.lean), [phase permutations](../lean/FiberBound/VPhase.lean), [bounded travel](../lean/FiberBound/VKey.lean) to a common anchor and [coset averaging](../lean/FiberBound/VAverage.lean) to restore invariance. The [phase alarm](../lean/FiberBound/VAlarms.lean) controls the chance of breaking a required equality.

The [observation model](../lean/FiberBound/VMarginalDefs.lean) permits any finite list, including repetitions and the empty list. The pattern is a Boolean matrix. A [transported label](../lean/FiberBound/VTrace.lean) distinguishes different labels in one bag. [Sampled observations](../lean/FiberBound/VSampling.lean) approximate the joint partition, and [rational density](../lean/FiberBound/VDensity.lean) removes the rational input restriction. The rational polytope is expressed as the compact linear image of the displayed finite system of nonnegative weights and rational equations. The optimization theorem gives a rational maximum on that image and suprema over actual laws.

The [decagon chart](../lean/FiberBound/CubicDefs.lean) uses the same shift condition with a free product of involutions. [Piece counts](../lean/FiberBound/CubicCount.lean) and [mass transport](../lean/FiberBound/CubicTransport.lean) bound the degree of a finite-cell law. [Periodic lines](../lean/FiberBound/CubicLines.lean) give approximants. In the proof of `lowDegree`, the general comparison supplies the priority estimate used in the text.

The names below are relative to `FiberBound`. Their final components are the corresponding names in `FiberBoundChallenge`.

| Companion | Lean | Meaning |
| --- | --- | --- |
| Theorem 1 | [`Virtual.virtuallyFree`](../lean/FiberBound/VInvariant.lean) | Given a free subgroup and a transversal, finite programs determine both thresholds. |
| Theorem 2 | [`Virtual.Marginal.marginalExact`](../lean/FiberBound/VMarginal.lean) | The compact projection of the balanced program equals the closures of both pattern sets. |
| Corollary 3 | [`Virtual.Marginal.signedOptimum`](../lean/FiberBound/VMarginal.lean) | A signed rational test has a rational maximum on the projection and the same supremum for both law classes. |
| Theorem 4 | [`Cubic.degreeThree`](../lean/FiberBound/CubicWitness.lean) | The decagon graph is cubic with boundary infimum 6/11 and bond threshold 12/5. |
| Lemma 5 | [`Virtual.windowExists`](../lean/FiberBound/VWindow.lean) | A connected finite window covers the edge table. |
| Lemma 6 | [`Virtual.Marginal.queryWindow`](../lean/FiberBound/VObservations.lean) | A common window covers all translates of the query by the coset representatives. |
| Lemma 7 | [`Virtual.coneCriterion`](../lean/FiberBound/VFinite.lean) | Feasible potentials characterize the upper bounds on mean degrees of finite sets. |
| Proposition 8 | [`Virtual.finiteExact`](../lean/FiberBound/VFinite.lean) | A rational minimizing potential certifies the finite threshold and the boundary infimum. |
| Lemma 9 | [`Virtual.tagFrequencies`](../lean/FiberBound/VFrequencies.lean) | An invariant finite-cell partition supplies balanced one-site and edge frequencies. |
| Lemma 10 | [`Virtual.phaseCut`](../lean/FiberBound/VEstimate.lean) | Rational frequencies give periodic finite-cell partitions with arbitrarily small loss in degree. |
| Proposition 11 | [`Virtual.invariantExact`](../lean/FiberBound/VInvariant.lean) | The rational maximum of the tag program equals the periodic, partition and bond suprema. |
| Lemma 12 | [`Cubic.decagonModel`](../lean/FiberBound/CubicModel.lean) | A dihedral permutation action realizes the decagon graph as a cubic Cayley graph. |
| Lemma 13 | [`Cubic.portPrice`](../lean/FiberBound/CubicPrice.lean) | The weight paid to a piece with a full port bounds its internal edges and full ports. |
| Proposition 14 | [`Cubic.decagonFinite`](../lean/FiberBound/CubicBall.lean) | Tree balls with partial leaf decagons approach the finite upper bound 27/11. |
| Proposition 15 | [`Cubic.decagonInvariant`](../lean/FiberBound/CubicWitness.lean) | Packing the fiber costs and cutting periodic lines give the invariant threshold 12/5. |
| Proposition 16 | [`Cubic.lowDegree`](../lean/FiberBound/CubicSmall.lean) | Cayley graphs of degree at most two have both suprema equal to their degree. |

The companion article explains input enumeration, identifies the subgroup of even words and gives an alternative proof of rationality via semilinearity. Its discussion of amenable invariant equivalence relations and the binary-field obstruction is outside the Lean development. The last argument uses [Chazottes and coauthors](https://arxiv.org/abs/1011.2442) for the square lattice.

## Integer packings on the free group

Sections 6 and 7 of the [companion](virtual.pdf) use [inverse coordinates](../lean/FiberBound/AxisDefs.lean). The point for $g$ is $(g^{-1},\ast)$ and $u,v$ are the free generators for the Boolean symbols false and true. The set `jumps A` consists of $u^jv^{\pm1}u^{-i}$ for $i,j\in A$. Primitive offsets mean $0\in A\subset\mathbb N$ and $\gcd A=1$. The [generation proof](../lean/FiberBound/AxisModel.lean) uses the gcd identity. The article's reduction from arbitrary nonsingleton finite sets by translation and dilation is in the text.

Membership in a packing tests the uniqueness of the offset for any covered integer. The fraction `covered A T L` counts covered sites in $[0,L)$, allowing starts in negative positions. [Periodization](../lean/FiberBound/AxisDensity.lean) keeps starts in $[-D,L)$ for $D=\max A$. The argument for [Newman's period bound](../lean/FiberBound/AxisPeriod.lean) proves that coverage of $2^D$ consecutive sites already suffices for a periodic tiling.

For each occupied port the [vertical edge](../lean/FiberBound/AxisGates.lean) toward a root is unique on its horizontal line, if it exists at that start. The [finite inequality](../lean/FiberBound/AxisEstimate.lean) and [averaging](../lean/FiberBound/AxisUpper.lean) control the upper bound via an equivariant packing. The explicit example uses the [line charges](../lean/FiberBound/AxisPrice.lean) and [matching of witnesses](../lean/FiberBound/AxisWitness.lean). The proof of the upper bound first uses [finite averaging](../lean/FiberBound/AxisBalance.lean) for periodic partitions, then invokes equality of the periodic and invariant suprema. The lower bound uses the [state permutations](../lean/FiberBound/AxisTokens.lean) and [finite runs](../lean/FiberBound/AxisTrack.lean).

| Statement | Declaration | Content |
| --- | --- | --- |
| Theorem 17 | [`Axis.tilingCriterion`](../lean/FiberBound/AxisCriterion.lean) | The invariant supremum reaches the finite bound exactly for integer tiles. |
| Corollary 18 | [`Axis.packingBounds`](../lean/FiberBound/AxisDensity.lean) | The supremum of periodic coverage bounds the gap from both sides. |
| Lemma 19 | [`Axis.axisGraph`](../lean/FiberBound/AxisModel.lean) | Signed jumps for primitive offsets generate the free group and give degree 2k². |
| Lemma 20 | [`Axis.gateEstimate`](../lean/FiberBound/AxisEstimate.lean) | A dense finite set contains a packing with explicitly bounded uncovered size. |
| Proposition 21 | [`Axis.axisFinite`](../lean/FiberBound/AxisFinite.lean) | The finite degree supremum is 2k and the boundary infimum is 2k²−2k. |
| Proposition 22 | [`Axis.packingUpper`](../lean/FiberBound/AxisUpper.lean) | An interval packing bound controls every invariant finite-cluster law. |
| Proposition 23 | [`Axis.packingLower`](../lean/FiberBound/AxisLower.lean) | A periodic packing gives periodic finite cells with an explicit degree guarantee. |
| Lemma 24 | [`Axis.tilePeriod`](../lean/FiberBound/AxisPeriod.lean) | Newman's integer tiling period bound follows by repeating a finite state. |
| Corollary 25 | [`Axis.rankTwo`](../lean/FiberBound/AxisExample.lean) | The spacing obstruction for the triple gives bounds 5 and 57/10. |
| Theorem 26 | [`Axis.rankTwoExact`](../lean/FiberBound/AxisExact.lean) | The degree-18 example has unattained invariant threshold 104/19 and finite bound 6. |
| Proposition 27 | [`Axis.chargeUpper`](../lean/FiberBound/AxisTariff.lean) | Balancing the charges on horizontal pieces gives the upper bound 104/19. |
| Proposition 28 | [`Axis.trackLower`](../lean/FiberBound/AxisYield.lean) | The explicit permutation action gives periodic laws approaching 104/19. |

## Replay

The [audit](../lean/scripts/Audit.lean) traverses the imported proof library and permits only `propext`, `Classical.choice` and `Quot.sound`. The [replay script](../checks/replay.py) compares the shared definitions verbatim, checks the labeled dependency table and compares Challenge and Solution exports using the [Comparator targets](../lean/palomar/FiberBound/comparator.json). See the [verification commands](../README.md#verification).
