# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/FiberBound/Challenge.lean) · [Solution](../lean/palomar/FiberBound/Solution.lean) · [Proof dependencies](paper_routes.tsv) · [Metadata](../lean/palomar/FiberBound/formalization.yaml)

## Model

The [Cayley chart](../lean/FiberBound/TreeDefs.lean) is a bijection $e:G\to V$. The predicate `cayley R e S` requires a finite symmetric generating set omitting the identity and $R(e(g),e(h))$ exactly when $g^{-1}h\in S$. Left multiplication induces `move e`. An element of `finiteScores R` is an average induced degree over a nonempty finite vertex set. The [boundary ratios](../lean/FiberBound/BondDefs.lean) count each edge leaving that set once. Nonamenability is expressed by $a<|S|$.

An element of [`bondScores R e S`](../lean/FiberBound/BondDefs.lean) is the expected degree at $e(1)$ of a measurable random symmetric subrelation of $R$ with finite connected components. In [`lawScores R e`](../lean/FiberBound/TreeDefs.lean) each outcome partitions the vertex set into finite cells, and all internal edges count. Both definitions quantify over probability spaces with a measure-preserving measurable equivalence for each group element, transporting the edge or partition coordinates. This implies invariance in distribution. An invariant distribution on the canonical coordinate space admits these equivalences by translation. The manuscript explains restriction to the invariant conull subspace with finite components and measurability of the finite cluster coordinates. No connectedness of a partition cell is required.

[`completion`](../lean/FiberBound/Components.lean) gives inclusion of partition scores in bond scores and domination of every bond score by a partition score. The propositions giving bounds use the partition formulation when convenient. The direct statements `degreeFour`, `bondThreshold` and `bondRegion` use bond scores. Thresholds are least upper bounds. A strict improvement of every finite-cluster law excludes attainment on infinite graphs. The limit region quantifies over every positive error and every lower bound on the degree.

The tree construction uses a free product of involutions indexed by $H$. A vertex consists of a tree element and a label in $H$. A compatible `presentation` is a Cayley chart whose left translations include all right translations of the tree. [`cayleyModel`](../lean/FiberBound/Cayley.lean) constructs such a chart by a semidirect product. The manuscript identifies this group with $H*C_2$. The [local budgets](../lean/FiberBound/Defs.lean) use a charge $u$ on a tree edge when the whole parent port is in the parent piece. The [flag graph](../lean/FiberBound/FlagDefs.lean) uses permutations to select subsets of a fixed size. The [mixed construction](../lean/FiberBound/Coordinates.lean) realizes directions with different supports using coordinates indexed by pairs.

## Compared statements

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

## Replay

The [audit](../lean/scripts/Audit.lean) traverses the imported proof library and permits only `propext`, `Classical.choice` and `Quot.sound`. The [replay script](../checks/replay.py) compares the shared definitions verbatim, checks the labeled dependency table and compares Challenge and Solution exports using the [Comparator targets](../lean/palomar/FiberBound/comparator.json). See the [verification commands](../README.md#verification).
