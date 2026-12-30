# Statement correspondence

[Paper](paper.pdf) · [TeX](paper.tex) · [Challenge](../lean/palomar/MayerRatios/Challenge.lean) · [Solution](../lean/palomar/MayerRatios/Solution.lean) · [Comparator](../lean/palomar/MayerRatios/comparator.json)

## Reading the statements

`MayerRatiosChallenge.graphRatio` concerns the signed connected-graph integral with one particle fixed. `graphMayer_eq_mayer` identifies this coefficient with its rooted tree expression at every order. `pressureSeries` identifies the coefficients with the thermodynamic pressure. The uniform estimate uses an absolute constant and starting index, independent of dimension and of the interaction. The ratio is stated at orders `n+1` and `n+2`.

`Repulsive` requires a measurable even function between zero and one, integrable with positive integral. The pair weight is one minus this function. The code uses Borel spaces and Lebesgue volume. Changes on null sets do not affect the gas coefficients. Theorems on the line sometimes specify the distribution of a random exclusion distance instead of a decreasing interaction. Its distribution function gives the gap weight, including the right-hand value at a jump.

## Scope

The bounds for the cycle criterion and fixed-order comparisons cover part of Theorem D. The stronger stability estimates, polymer application and virial inverse argument are in the paper.

Theorem N is expressed by a physical inverse with a path-connected regular approach and a local quadratic coordinate. The successive inverse germs, higher remainder estimates and openness of simultaneous strict moment tests are in the paper. Interlacing in Theorem W is deduced from a determinant inequality.

Theorem AB takes the packing, covering and contact-volume inequalities as assumptions. The pressure, density and entropy implications use explicit hypotheses. Theorems AG and AI use the bulk asymptotic. Exact counts by deletion in Theorem AH are an abstract implication.

The three-dimensional packing estimates, compatible tori, joint and iterated limits, sharp examples for free-wall entropy, local order and virial tests beyond supporting estimates are treated in the paper.

In the free cube criterion the variable `L` is a real side length. The collar estimate is `cubeSurfaceReal`. The closed-set upper bound in `Counts.largeDeviations` tests all finite exponents below the infimum of the rate. The rate is infinite on nonpositive shortfalls. The lower bound tests positive points in open sets. The bulk limit in `sphereThreshold` is the limit of the pressure after subtracting its leading linear and logarithmic terms.

## Correspondence

Names in the middle column are in `MayerRatiosChallenge`. Each link opens the proof in the library. The comparator checks the statement in Solution against the self-contained template in Challenge. Statements grouped under a theorem can supply an ingredient of its proof.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Main theorem, Section 2 | [`graphRatio`](../lean/MayerRatios/Rods.lean#L56) | Uniform consecutive ratio bound for the signed sum over connected graphs. |
| Main theorem, Section 2 | [`activityLaw`](../lean/MayerRatios/Activity.lean#L32) | The activity radius and the limit of the consecutive coefficient ratio. |
| Main theorem, Section 2 | [`graphMayer_eq_mayer`](../lean/MayerRatios/Connected.lean#L56) | The signed connected graph definition equals the rooted tree definition at every order. |
| Main theorem, Section 2 | [`thermodynamic`](../lean/MayerRatios/Positive.lean#L16) | Positive activity, with no assumption of analyticity at high activity. |
| Main theorem, Section 2 | [`pressureSeries`](../lean/MayerRatios/Positive.lean#L27) | The positive-activity pressure coincides with the signed Mayer series through its radius. |
| Theorem A, Section 3 | [`growthBounds`](../lean/MayerRatios/Activity.lean#L14) | Universal growth bounds and finite-order estimates. |
| Theorem A, Section 3 | [`growthRange`](../lean/MayerRatios/Range.lean#L23) | The exact range is realized in dimension one. |
| Theorem A, Section 3 | [`rodEquality`](../lean/MayerRatios/RodEquality.lean#L26) | Equivalent equality cases in the coefficient, growth and critical pressure bounds. |
| Theorem A, Section 3 | [`coefficientEquality`](../lean/MayerRatios/HardEqual.lean#L82) | Equality at a single rooted coefficient characterizes rods. |
| Theorem B, Section 4 | [`differenceBounds`](../lean/MayerRatios/Differences.lean#L20) | Higher differences on the exponential growth scale, uniformly over all interactions. |
| Theorem B, Section 4 | [`pressureContinuation`](../lean/MayerRatios/Circle.lean#L17) | Holomorphic continuation of the pressure on the angular domain in physical units. |
| Theorem B, Section 4 | [`pressureSingularity`](../lean/MayerRatios/CircleSingular.lean#L54) | No analytic germ at the negative endpoint can continue the pressure from the disc. |
| Theorem C, Section 5 | [`dimensionEdge`](../lean/MayerRatios/Dimension.lean#L22) | Radial bound and critical tail at fixed dimension and interaction. |
| Theorem C, Section 5 | [`uniformEdge`](../lean/MayerRatios/Boundary.lean#L32) | Differential inequality and uniform control up to the edge. |
| Theorem C, Section 5 | [`edgeSum`](../lean/MayerRatios/Boundary.lean#L42) | Absolute convergence of the pressure at its critical modulus, with a universal bound. |
| Theorem C, Section 5 | [`pressureCeiling`](../lean/MayerRatios/ValueCeiling.lean#L91) | Comparison with the unrooted Cayley series, followed by the radial tail. |
| Theorem C, Section 5 | [`edgeRange`](../lean/MayerRatios/Value.lean#L70) | The full interval of limiting absolute pressures occurs already on the line. |
| Theorem C, Section 5 | [`markedMass`](../lean/MayerRatios/BranchLaw.lean#L15) | Cumulative susceptibility at the edge. |
| Theorem C, Section 5 | [`markedEdge`](../lean/MayerRatios/BranchLaw.lean#L24) | Divergence and lower growth of the susceptibility. |
| Theorem C, Section 5 | [`volumeExp`](../lean/MayerRatios/Logarithm.lean#L16) | Finite regions have a zero-free closed disk, including the critical circle. |
| Theorem D, Section 6 | [`cycleGap`](../lean/MayerRatios/CycleGap.lean#L76) | The triangle and four-cycle contributions force a logarithmic gap. |
| Theorem D, Section 6 | [`cayleyLoss`](../lean/MayerRatios/CayleyLoss.lean#L50) | Loss relative to the Cayley value at each fixed order. |
| Theorem D, Section 6 | [`treeEndpoint`](../lean/MayerRatios/TreeEndpoint.lean#L58) | A criterion for approach to the tree endpoint in varying dimension. |
| Theorem E, Section 7 | [`fieldDomain`](../lean/MayerRatios/ProfileDomain.lean#L16) | A common zero-free region for all finite activity profiles. |
| Theorem E, Section 7 | [`folnerDomain`](../lean/MayerRatios/ProfileHolomorphic.lean#L15) | Normalized holomorphic logarithms converge throughout the common zero-free region. |
| Theorem F, Section 8 | [`freeBoundary`](../lean/MayerRatios/Shore.lean#L19) | All positive activities admit a two-sided estimate in terms of boundary interaction. |
| Theorem F, Section 8 | [`boundaryCriterion`](../lean/MayerRatios/Shore.lean#L80) | A single pressure value detects Følner convergence. |
| Theorem G, Section 9 | [`guardPressure`](../lean/MayerRatios/ShoreGuard.lean#L126) | Enlarging the region trades volume against residual boundary interaction. |
| Theorem G, Section 9 | [`clippedPressure`](../lean/MayerRatios/Enclosure.lean#L18) | A pointwise choice of costs on the exterior. |
| Theorem H, Section 10 | [`edgeApproach`](../lean/MayerRatios/Front.lean#L17) | Approaching the negative edge is equivalent to having arbitrarily full patches. |
| Theorem H, Section 10 | [`edgeMultiplicity`](../lean/MayerRatios/Front.lean#L37) | Positive zero density requires a positive volume fraction at each fixed scale. |
| Theorem H, Section 10 | [`edgeFull`](../lean/MayerRatios/FrontCover.lean#L114) | Full volume fraction at every scale is the Følner condition. |
| Theorem I, Section 11 | [`shellPressure`](../lean/MayerRatios/MatrixFailure.lean#L20) | The exact pressure equation for a core of length three and an excluded shell. |
| Theorem I, Section 11 | [`negativeSquare`](../lean/MayerRatios/MatrixFailure.lean#L28) | A translation-invariant gas with a negative Hankel direction. |
| Theorem I, Section 11 | [`noSymmetricPowers`](../lean/MayerRatios/MatrixFailure.lean#L35) | Symmetric powers cannot represent these moments, even in a real pre-Hilbert space. |
| Theorem J, Section 12 | [`lateFailure`](../lean/MayerRatios/MatrixFailure.lean#L43) | No finite initial block certifies Hankel positivity, even within this family. |
| Theorem J, Section 12 | [`smoothFailure`](../lean/MayerRatios/SmoothFailure.lean#L18) | Arbitrarily late failure for smooth, even, compactly supported nonnegative potentials. |
| Theorem K, Section 13 | [`nonrealObstruction`](../lean/MayerRatios/Nonreal.lean#L18) | No single analytic pressure on the upper and right half-planes extends the physical law. |
| Theorem L, Section 14 | [`everyShiftFails`](../lean/MayerRatios/EveryShift.lean#L43) | Deleting any finite prefix still leaves a negative square for narrow gaps. |
| Theorem L, Section 14 | [`fixedShiftPasses`](../lean/MayerRatios/TailTests.lean#L42) | Every fixed test with a fixed shift passes in a sufficiently small right neighbourhood. |
| Theorem M, Section 15 | [`nonrealZeros`](../lean/MayerRatios/Zeros.lean#L61) | One activity for any probe gas certifies a positive density of nonreal zeros. |
| Theorem M, Section 15 | [`shiftedFailure`](../lean/MayerRatios/ShiftedFailure.lean#L16) | A shifted obstruction for a gap of width one. |
| Theorem M, Section 15 | [`smoothShifted`](../lean/MayerRatios/ShiftedFailure.lean#L24) | Smooth finite potentials can have a shifted negative square. |
| Theorem N, Section 16 | [`softObstruction`](../lean/MayerRatios/SoftObstruction.lean#L17) | Theorem `th:robust`. No holomorphic upper continuation of the pressure germ exists and every shifted Hankel test eventually fails near each narrow gap. |
| Theorem N, Section 16 | [`squareBranch`](../lean/MayerRatios/FocalBranch.lean#L18) | Regular continuation of the physical inverse to a punctured neighborhood of a simple branch point, with a holomorphic quadratic coordinate. |
| Theorem N, Section 16 | [`smoothTails`](../lean/MayerRatios/SoftObstruction.lean#L37) | A smooth potential can pass a prescribed finite family of tests while having a negative square for every shift. |
| Theorem O, Section 17 | [`monotoneMoments`](../lean/MayerRatios/MonotoneMoments.lean#L30) | The moment integral on a strictly decreasing curve for monotone gap weights. |
| Theorem O, Section 17 | [`monotoneHankel`](../lean/MayerRatios/MonotoneMoments.lean#L41) | All the Hankel tests are strictly positive for nonzero polynomials. |
| Theorem O, Section 17 | [`monotonePressure`](../lean/MayerRatios/MonotonePressure.lean#L55) | Analytic continuation of the pressure to the plane cut at the negative activity edge. |
| Theorem O, Section 17 | [`monotoneJacobi`](../lean/MayerRatios/MonotoneMoments.lean#L48) | Orthonormal polynomials give a bounded symmetric tridiagonal representation. |
| Theorem P, Section 18 | [`highBarrier`](../lean/MayerRatios/HighBarrier.lean#L18) | Positive linear density of partition zeros in any prescribed narrow sector. |
| Theorem Q, Section 19 | [`lowBarrier`](../lean/MayerRatios/LowBarrier.lean#L16) | Low square barriers have no limiting zeros in the slit plane. |
| Theorem R, Section 20 | [`cutTest`](../lean/MayerRatios/CutTest.lean#L31) | Testing only negative activities determines the largest possible excess growth. |
| Theorem S, Section 21 | [`barrierTransition`](../lean/MayerRatios/SwitchTheorem.lean#L77) | At full width there is a sharp transition in the limiting location of partition zeros. |
| Theorem T, Section 22 | [`sectorFree`](../lean/MayerRatios/Sector.lean#L19) | Tilted second moments give a sector without accumulation of zeros. |
| Theorem T, Section 22 | [`atomSector`](../lean/MayerRatios/Sector.lean#L49) | A positive atom at the core suffices for a sector. |
| Theorem U, Section 23 | [`genericSectors`](../lean/MayerRatios/SectorGeneric.lean#L57) | In the weak topology a generic fixed law has zeros in every positive sector. |
| Theorem U, Section 23 | [`smoothSectors`](../lean/MayerRatios/SmoothSectors.lean#L17) | A fixed smooth monotone Mayer function with zeros in every positive sector. |
| Theorem V, Section 24 | [`realZeros`](../lean/MayerRatios/RodsZeros.lean#L17) | Universal real-rootedness is equivalent to log concavity of the gap probabilities. |
| Theorem X, Section 26 | [`intervals`](../lean/MayerRatios/IslandTest.lean#L29) | Uniform activity on unions of at most six intervals tests convexity of the gap cost. |
| Theorem Y, Section 27 | [`concaveZeros`](../lean/MayerRatios/ConcaveZeros.lean#L18) | Log concavity of cell masses excludes limiting zeros away from the cut. |
| Theorem Z, Section 28 | [`bondVariation`](../lean/MayerRatios/FlowBond.lean#L18) | Bond differentiation with a uniform bound for the error in the convolution. |
| Theorem Z, Section 28 | [`criticalPoint`](../lean/MayerRatios/VaryPeak.lean#L16) | The characteristic map has an interior maximum at positive added mass. |
| Theorem Z, Section 28 | [`diffuseLimit`](../lean/MayerRatios/FlowPoint.lean#L86) | Diffuse additions attain the lower bound in the limit. |
| Theorem Z, Section 28 | [`infimumRadius`](../lean/MayerRatios/FlowExtremeDiffuse.lean#L104) | The infimum ranges over all repulsions above f with fixed extra mass. |
| Theorem Z, Section 28 | [`holderRadius`](../lean/MayerRatios/Modulus.lean#L84) | Uniform modulus of the logarithmic activity radius on a fixed mass class. |
| Theorem Z, Section 28 | [`maximumProfile`](../lean/MayerRatios/PhiMax.lean#L41) | The unique maximizer is characterized by the stationarity equation. |
| Theorem Z, Section 28 | [`profileLimit`](../lean/MayerRatios/PhiLimit.lean#L74) | Leading loss of radius as the relative change tends to zero from the right. |
| Theorem Z, Section 28 | [`optimalProfile`](../lean/MayerRatios/Phi.lean#L18) | Rods are exactly the interactions for which the uniform comparison is optimal. |
| Theorem AA, Section 29 | [`strictChange`](../lean/MayerRatios/PhiRod.lean#L17) | Any individual increase of positive mass gives strict comparison, even for signed changes. |
| Theorem AA, Section 29 | [`energyGap`](../lean/MayerRatios/EnergyGap.lean#L18) | Loss in the radius estimate from the closed path with four edges. |
| Theorem AA, Section 29 | [`unattained`](../lean/MayerRatios/EnergyGap.lean#L45) | No positive addition of a fixed mass attains the infimal radius. |
| Theorem AA, Section 29 | [`energyCriterion`](../lean/MayerRatios/EnergyCriterion.lean#L78) | The radius converges to its infimum precisely for additions of vanishing additive energy. |
| Theorem AA, Section 29 | [`sharpExclusions`](../lean/MayerRatios/Optimum.lean#L166) | Sharp fixed-mass modulus for pure exclusions. |
| Theorem AB, Sections 30 to 33 | [`sphereRepulsive`](../lean/MayerRatios/Sphere.lean#L15) | The hard-sphere interaction satisfies the assumptions. |
| Theorem AB, Sections 30 to 33 | [`highPressure`](../lean/MayerRatios/HotLimit.lean#L79) | Convergence and error estimates from the packing, covering and volume comparison inequalities. |
| Theorem AB, Sections 30 to 33 | [`densityRate`](../lean/MayerRatios/HotSlope.lean#L57) | A uniform estimate over all supporting slopes, including corners. |
| Theorem AB, Sections 30 to 33 | [`entropyRate`](../lean/MayerRatios/HotEntropy.lean#L109) | The dual entropy with the same error order as the pressure. |
| Theorem AH, Section 37 | [`exactCounts`](../lean/MayerRatios/EnclosureExact.lean#L14) | Deletion turns an interval large deviation principle into an exact count limit. |
| Theorem AI, Section 38 | [`wallWeights`](../lean/MayerRatios/EnclosureWeights.lean#L36) | Deletion and comparison for arbitrary walls acting on entire configurations. |
| Theorem AI, Section 38 | [`enclosedCounts`](../lean/MayerRatios/Enclosure.lean#L30) | From the bulk pressure limit to large deviations, exact counts and entropy under the enclosing hypotheses. |
| Theorem AG, Section 40 | [`sphereThreshold`](../lean/MayerRatios/WallThreshold.lean#L17) | Necessary and sufficient scale for the free cube count law, given the bulk pressure limit. |
