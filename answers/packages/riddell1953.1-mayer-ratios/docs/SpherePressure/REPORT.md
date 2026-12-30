# High-activity pressure and the order of limits for hard spheres

[Paper](paper.pdf) · [TeX](paper.tex) · [Challenge](../../lean/palomar/SpherePressure/Challenge.lean) · [Solution](../../lean/palomar/SpherePressure/Solution.lean) · [Comparator](../../lean/palomar/SpherePressure/comparator.json) · [Metadata](../../lean/palomar/SpherePressure/formalization.yaml)

## Statement correspondence

From contact volume bounds, strict convexity, canonical convergence, shell estimates and a radial volume factorization, the pressure times the excess volume per particle tends to three in both iterated limits. The geometric and ensemble inputs are proved in the paper.

The integral `periodicIntegral` uses fractional cell coordinates with reference volume $N/\sqrt{2}$. The test over integer period images cubes the squared length so the dilation appears as $(1+\delta)^2$. For the cubes the reference period matrix is $m\sqrt2 I$ and $N=4m^3$.

`ContactBounds` specifies the bounded contact values, the lower bound for sufficiently large fixed blocks and the upper bound at $k=\lfloor t^{1/27}\rfloor$. `CanonicalLimit` compares the per-volume log integrals to the concave dual. `ShellBounds` uses a convex tilted profile differentiable at zero, together with a tangent estimate and an approximation by diameter changes. The volume derivative in `canonicalVolumeDerivative` is taken at $V=N(1+\delta)/\sqrt2$. The nonzero limiting pressure gives eventual differentiability under these hypotheses. `RadialVolume` factors out $\delta^{3(N-1)}$ with a differentiable, Lipschitz remainder bounded below by a positive constant.

## Scope of the formal proof

The pressure constant is conditional on ContactBounds. The local Kepler estimates, geometric matching, contact inequalities, covering and lower construction are outside Lean.

The bulk derivative argument assumes strict convexity, the canonical limits and the shell estimates. It establishes the physical derivative eventually at fixed positive excess volume. The insertion formula and the varying density assertion of Theorem A are treated in the paper.

The finite-system coefficient uses RadialVolume. The isolated maximizers, all contact images, Lipschitz factor and the direct contact formula for short periods are treated in the paper.

The periodic integral uses fractional coordinates and the prescribed reference volume. The paper checks lattice covolume, compatible packings, period growth and the inputs on each family. The combined Lean statements take the radial input for all sufficiently large indices.

## Proof references

The names below are in `SpherePressureChallenge`. The [route table](paper_routes.tsv) pairs each statement with its implementation. Each proof link points to the shared library. The comparator checks the solution against the self-contained statement file.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Proposition 1, Section 2 | [`sphereRepulsive`](../../lean/MayerRatios/Sphere.lean#L15) | The hard-sphere interaction satisfies the assumptions. |
| Proposition 1, Section 2 | [`thermodynamic`](../../lean/MayerRatios/Positive.lean#L16) | Grand pressure on integer cube sides, convexity and the ideal-gas bound. |
| Proposition 1, Section 2 | [`pressureConstant`](../../lean/MayerRatios/ContactLimit.lean#L27) | The contact bounds imply convergence of the block values and the pressure constant. |
| Proposition 1, Section 2 | [`supportingLimit`](../../lean/MayerRatios/Supporting.lean#L17) | Convergence of the centered pressure controls every supporting slope. |
| Section 2.10 and Theorem B | [`pinnedLimit`](../../lean/MayerRatios/Radial.lean#L32) | The radial volume hypothesis implies the finite-size coefficient. |
| Sections 2.7 to 2.9 and Theorem A | [`canonicalPressureLimit`](../../lean/MayerRatios/ShellConvergence.lean#L61) | Convergence at fixed excess volume given the pressure expansion and the ensemble estimates. |
| Sections 2.7 to 2.9 and Theorem A | [`canonicalVolumeDerivative`](../../lean/MayerRatios/VolumeDerivative.lean#L37) | Under the same inputs the rescaled derivative eventually equals the derivative in physical volume. |
| Theorem B, Section 4 | [`periodicLimits`](../../lean/MayerRatios/PeriodicLimits.lean#L21) | Iterated limits for the periodic integrals under the contact, ensemble and radial hypotheses. |
| Main theorem, Section 2 | [`cubicLimits`](../../lean/MayerRatios/PeriodicLimits.lean#L42) | Iterated limits for the compatible cubic cells under the contact, ensemble and radial hypotheses. |
