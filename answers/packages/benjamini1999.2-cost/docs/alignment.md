# Correspondence with the paper

[Scope and verification](REPORT.md) · [Proof dependencies](lean_routes.tsv) · [Proof comparisons](route_differences.tsv)

| Paper | Library proof | Statement |
| --- | --- | --- |
| Main theorem | [`degreeThree`](../lean/FiberBound/CubicWitness.lean#L50) | The decagon graph is cubic with boundary infimum 6/11 and bond threshold 12/5. |
| Equation (1) | [`isoperimetry`](../lean/FiberBound/Components.lean#L186) | The finite-score supremum and edge-boundary infimum sum to the degree. |
| Equation (2) | [`zeroProfile`](../lean/FiberBound/RenewalClusters.lean#L134) | At θ = 0 the set of expected degrees equals that for laws with only finite clusters. |
| Theorem A | [`rootInterval`](../lean/FiberBound/Interval.lean#L14) | All expected degrees at each θ, including the lower endpoint 2θ and strictness of the upper bound when θ < 1. |
| Equation (3) | [`infiniteProfile`](../lean/FiberBound/Renewal.lean#L16) | The supremum at a prescribed probability θ of an infinite cluster through the root is (1−θ)b+θd. It is attained precisely at θ = 1. |
| Theorem B | [`universal`](../lean/FiberBound/Universal.lean#L29) | Universal comparison, ratio bound and normalized discrepancy bound. |
| Theorem C | [`strictBound`](../lean/FiberBound/Strict.lean#L59) | The lower curve and discrepancy bound are strict at each nonamenable graph. |
| Theorem C, bond formulation | [`bondThreshold`](../lean/FiberBound/Threshold.lean#L49) | The direct bond threshold, its nonattainment and its finite-degree improvement. |
| Equation (4) | [`partialPriority`](../lean/FiberBound/Growth.lean#L62) | The bound at every nonnegative stopping parameter, with strictness if a > 2. |
| Theorem D | [`optimizedBound`](../lean/FiberBound/Growth.lean#L79) | The optimized value is a lower bound for b when a < d. Equality is equivalent to a = 2. The library proves the maximizing argument and value in GrowthCurve.lean. |
| Theorem E | [`addThresholds`](../lean/FiberBound/CartesianTriple.lean#L47) | Realizable triples for nonamenable Cayley graphs are closed under addition. |
| Equation (5) | [`productThresholds`](../lean/FiberBound/CartesianTriple.lean#L32) | For the specified factors, the proof constructs the Cartesian product and proves additivity of degree and of both suprema. |
| Equation (6) | [`everyDegreeGap`](../lean/FiberBound/CartesianTriple.lean#L93) | At each degree d ≥ 3 the triple (d,d−6/11,d−3/5) is realized. |
| Equation (7) | [`degreeFour`](../lean/FiberBound/Four.lean#L39) | A Cayley graph of degree four has bond threshold 28/9 and finite-set threshold 16/5. |
| Theorem F | [`bondRegion`](../lean/FiberBound/Threshold.lean#L75) | The normalized limit region for invariant open-bond laws with finite clusters. |
| Theorem F, partition formulation | [`closedRegion`](../lean/FiberBound/Region.lean#L14) | The equivalent limit region using finite-cell laws. |
| Theorem G | [`uniformRegion`](../lean/FiberBound/Cartesian.lean#L14) | One degree threshold per error works for the whole normalized region. |
| Equation (8) | [`exactDegreeRegion`](../lean/FiberBound/Cartesian.lean#L26) | The region is characterized by approximation at every sufficiently large prescribed degree. |
| Theorem H | [`virtuallyFree`](../lean/FiberBound/VInvariant.lean#L51) | Given a free subgroup and a transversal, finite programs determine both thresholds. |
| Theorem I | [`marginalExact`](../lean/FiberBound/VMarginal.lean#L19) | The compact projection of the balanced program equals the closures of both pattern sets. |
| Corollary 1 | [`signedOptimum`](../lean/FiberBound/VMarginal.lean#L33) | A signed rational test has a rational maximum on the projection and the same supremum for both law classes. |
| Theorem J | [`tilingCriterion`](../lean/FiberBound/AxisCriterion.lean#L56) | The invariant supremum reaches the finite bound exactly for integer tiles. |
| Corollary 2 | [`packingBounds`](../lean/FiberBound/AxisDensity.lean#L132) | The supremum of periodic coverage bounds the gap from both sides. |
| Theorem K | [`rankTwoExact`](../lean/FiberBound/AxisExact.lean#L20) | The degree-18 example has unattained invariant threshold 104/19 and finite bound 6. |
| Lemma 3 | [`completion`](../lean/FiberBound/Components.lean#L122) | Completing cells and taking finite connected components preserve the supremum. |
| Equation (11) | [`transport`](../lean/FiberBound/Extremes.lean#L54) | Inversion interchanges sent and received mass. |
| Proposition 4 | [`nonattainment`](../lean/FiberBound/Merging.lean#L214) | Strict improvement by merging whole cells. Lyons and Peres credit Häggström in the comment on Exercise 8.35. |
| Lemma 5 | [`decagonModel`](../lean/FiberBound/CubicModel.lean#L168) | A dihedral permutation action realizes the decagon graph as a cubic Cayley graph. |
| Lemma 6 | [`portPrice`](../lean/FiberBound/CubicPrice.lean#L95) | The weight paid to a piece with a full port bounds its internal edges and full ports. |
| Proposition 7 | [`decagonFinite`](../lean/FiberBound/CubicBall.lean#L119) | Tree balls with partial leaf decagons approach the finite upper bound 27/11. |
| Proposition 8 | [`decagonInvariant`](../lean/FiberBound/CubicWitness.lean#L22) | Packing the fiber costs and cutting periodic lines give the invariant threshold 12/5. |
| Proposition 9 | [`lowDegree`](../lean/FiberBound/CubicSmall.lean#L113) | Cayley graphs of degree at most two have both suprema equal to their degree. |
| Proposition 10 | [`translateBound`](../lean/FiberBound/Sampling.lean#L171) | Minimum-priority translates give an invariant partition from a finite score. |
| Proposition 11 | [`isolatedBound`](../lean/FiberBound/Strict.lean#L17) | Independent marks reassign isolated vertices and yield a quantitative gain. |
| Equation (13) | [`bonusBound`](../lean/FiberBound/Growth.lean#L109) | An arbitrary nonempty finite set F gives an additional lower bound via disjoint winning translates and the size of FF⁻¹. |
| Theorem 12 | [`strictGap`](../lean/FiberBound/Main.lean#L17) | Complement ports give a strict gap and periodic partitions approach the threshold. |
| Lemma 13 | [`cayleyModel`](../lean/FiberBound/Cayley.lean#L122) | The complement ports admit a Cayley presentation containing the tree shifts. |
| Lemma 14 | [`piece`](../lean/FiberBound/Piece.lean#L16) | Local edge charges are bounded by the piece budget and are strict at zero input. |
| Equation (14) | [`projected`](../lean/FiberBound/Sum.lean#L16) | Cancel outgoing and incoming charges over the occupied tree. |
| Equation (15) | [`singleBudget`](../lean/FiberBound/Sum.lean#L32) | The single-set budget is bounded by the target rate times the piece size. |
| Equation (16) | [`singleBall`](../lean/FiberBound/Sum.lean#L50) | The ball edge counts converge to the claimed density. |
| Proposition 15 | [`finiteThreshold`](../lean/FiberBound/Balls.lean#L170) | Fully branched balls with partial leaf fibers give the finite supremum. |
| Equation (17) | [`partition`](../lean/FiberBound/Extremes.lean#L16) | Total piece budget for every partition of a fiber. |
| Proposition 16 | [`invariantUpper`](../lean/FiberBound/InvBound.lean#L100) | Averaging the packed budget gives a strict bound on every invariant partition law. |
| Equation (18) | [`periodicInvariant`](../lean/FiberBound/Periods.lean#L18) | Periodic means are invariant finite-cell means. |
| Proposition 17 | [`periodicConstruction`](../lean/FiberBound/Cover.lean#L193) | Involutions on a finite state space orient and cut the active lines periodically. |
| Equation (19) | [`cuts`](../lean/FiberBound/Extremes.lean#L64) | The degree contribution for a general cut fraction. |
| Equation (20) | [`separation`](../lean/FiberBound/Extremes.lean#L74) | The threshold gap and the edge-isoperimetric constant are positive. |
| Lemma 18 | [`selector`](../lean/FiberBound/Threshold.lean#L19) | Selectors on independent uniform flags agree at most at the mean Jaccard rate. |
| Theorem 19 | [`flagFamily`](../lean/FiberBound/Family.lean#L22) | The flag Cayley graph has the stated degree and bounds on both thresholds. |
| Equation (23) | [`additiveExamples`](../lean/FiberBound/Family.lean#L129) | The single-label construction approaches discrepancy one sixth of the degree. |
| Theorem 20 | [`sharpEnvelope`](../lean/FiberBound/Envelope.lean#L14) | The mixed construction approaches the lower curve at any interior abscissa. |
| Equation (28) | [`envelopeEstimate`](../lean/FiberBound/Threshold.lean#L28) | Finite parameters give explicit errors at arbitrarily large degrees. |
| Corollary 21 | [`sharpFactor`](../lean/FiberBound/Family.lean#L106) | Ratios approach one half along nonamenable Cayley graphs. |
| Corollary 22 | [`sharpDiscrepancy`](../lean/FiberBound/Envelope.lean#L43) | The normalized discrepancy approaches its universal upper bound. |
| Lemma 23 | [`windowExists`](../lean/FiberBound/VWindow.lean#L60) | A connected finite window covers the edge table. |
| Lemma 24 | [`queryWindow`](../lean/FiberBound/VObservations.lean#L23) | A common window covers all translates of the query by the coset representatives. |
| Lemma 25 | [`coneCriterion`](../lean/FiberBound/VFinite.lean#L20) | Feasible potentials characterize the upper bounds on mean degrees of finite sets. |
| Proposition 26 | [`finiteExact`](../lean/FiberBound/VFinite.lean#L29) | A rational minimizing potential certifies the finite threshold and the boundary infimum. |
| Lemma 27 | [`tagFrequencies`](../lean/FiberBound/VFrequencies.lean#L142) | An invariant finite-cell partition supplies balanced one-site and edge frequencies. |
| Lemma 28 | [`phaseCut`](../lean/FiberBound/VEstimate.lean#L115) | Rational frequencies give periodic finite-cell partitions with arbitrarily small loss in degree. |
| Proposition 29 | [`invariantExact`](../lean/FiberBound/VInvariant.lean#L26) | The rational maximum of the tag program equals the periodic, partition and bond suprema. |
| Lemma 30 | [`axisGraph`](../lean/FiberBound/AxisModel.lean#L77) | Signed jumps for primitive offsets generate the free group and give degree 2k². |
| Lemma 31 | [`gateEstimate`](../lean/FiberBound/AxisEstimate.lean#L100) | A dense finite set contains a packing with explicitly bounded uncovered size. |
| Proposition 32 | [`axisFinite`](../lean/FiberBound/AxisFinite.lean#L98) | The finite degree supremum is 2k and the boundary infimum is 2k²−2k. |
| Proposition 33 | [`packingUpper`](../lean/FiberBound/AxisUpper.lean#L80) | An interval packing bound controls every invariant finite-cluster law. |
| Proposition 34 | [`packingLower`](../lean/FiberBound/AxisLower.lean#L36) | A periodic packing gives periodic finite cells with an explicit degree guarantee. |
| Lemma 35 | [`tilePeriod`](../lean/FiberBound/AxisPeriod.lean#L107) | Newman's integer tiling period bound follows by repeating a finite state. |
| Corollary 36 | [`rankTwo`](../lean/FiberBound/AxisExample.lean#L76) | The spacing obstruction for the triple gives bounds 5 and 57/10. |
| Proposition 37 | [`chargeUpper`](../lean/FiberBound/AxisTariff.lean#L72) | Balancing the charges on horizontal pieces gives the upper bound 104/19. |
| Proposition 38 | [`trackLower`](../lean/FiberBound/AxisYield.lean#L121) | The explicit permutation action gives periodic laws approaching 104/19. |
