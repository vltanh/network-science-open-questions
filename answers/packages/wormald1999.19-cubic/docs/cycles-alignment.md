# Formal correspondence for the short cycles paper

[Manuscript](cycles.pdf) · [Challenge](../lean/palomar/LastCycles/Challenge.lean) · [Solution](../lean/palomar/LastCycles/Solution.lean) · [Comparator](../lean/palomar/LastCycles/comparator.json) · [Proof dependencies](cycles_routes.tsv) · [Dependency notes](cycles_differences.tsv)

## The process and counts

The [accepted chain](../lean/LateClique/Process.lean) starts empty. Each eligible unordered pair has both orientations in `options`. The mean over this finite set defines one transition, with the graph held fixed once the set is empty. The horizon is the integer part of $dn/2$. The [cycle definitions](../lean/LastCycles/Defs.lean) count injections mapping each successive pair, including the closing pair, to an edge. Chords are permitted. [Rotation and reversal](../lean/LastCycles/Orbit.lean) give twice the length as the multiplicity of an unoriented cycle. For the process truncated at $S$, `runTo` takes the next edge if the current exposure is strictly below $S$. The increments come from [ExposureDefs](../lean/LateClique/ExposureDefs.lean).

The [labelled pattern notation](../lean/LastCycles/LimitDefs.lean) encodes the differential equations as `flow`. The predicate `oriented` excludes loops and simultaneous opposite pairs. The function `cycleRate` divides the zero-reserve perimeter profile by twice the length. [Uniqueness](../lean/LastCycles/UniqueFlow.lean) applies on nonnegative exposures. In `factorialProduct` the list of lengths encodes all multiplicities, including the empty list. The [count law](../lean/LastCycles/CountDefs.lean) tests arbitrary finite sets of count vectors with a bound uniform in the test set. The supremum is the full weighted absolute sum.

## Results

The implementation namespace is `LastCycles`. The Solution exposes the matching statements in `LastCyclesChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | [`boundedMoments`](../lean/LastCycles/LateFirst.lean) | Uniformly bounded moments of all fixed orders for each fixed cycle length. |
| Theorem 2 | [`lateMean`](../lean/LastCycles/LateFirst.lean) | Upper bound on the mean number of terminal cycles after fixed discrete exposure. |
| Corollary 3 | [`lateMoments`](../lean/LastCycles/Interpolation.lean) | Transfer of moments from fixed exposure to the terminal graph. |
| Corollary 4 | [`conditionedMoments`](../lean/LastCycles/Conditional.lean) | Asymptotic equivalence in absolute error of conditional and unconditional moments. |
| Proposition 5 | [`flowExists`](../lean/LastCycles/ODE.lean) | Existence of the triangular differential system for all finite label sets. |
| Theorem 6 | [`patternLimit`](../lean/LastCycles/PatternLimit.lean) | Uniform labelled pattern law at each fixed exposure, including degree reserves. |
| Theorem 7 | [`poissonMoments`](../lean/LastCycles/PoissonMoments.lean) | Positive means and all mixed factorial moments, with and without regularity conditioning. |
| Theorem 8 | [`poissonLaw`](../lean/LastCycles/Variation.lean) | Joint convergence in polynomially weighted variation, including regularity conditioning. |
| Theorem 9 | [`boundaryMean`](../lean/LastCycles/Boundary.lean) | Mean bound uniform through exposures near the logarithm of the order. |
| Theorem 10 | [`catalanTail`](../lean/LastCycles/Catalan.lean) | Catalan limits for the fixed-exposure profile derivative and integrated tail. |

The [population estimate](../lean/LateClique/Track.lean) bounds rapid exposure. For a prescribed schedule, [Potential](../lean/LastCycles/Potential.lean) and [Envelope](../lean/LastCycles/Envelope.lean) control the product, [BinSum](../lean/LastCycles/BinSum.lean) sums stamps and [Thaw](../lean/LastCycles/Thaw.lean) bounds the contribution lost at a violation. The [saturation theorem](../lean/LateClique/ExactStage.lean) gives the positive conditioning probability tending to one on the nontrivial filter of orders with even $dn$.

The profile proof uses [population errors weighted by prescribed edges](../lean/LastCycles/Energy.lean), [pattern dynamics](../lean/LastCycles/Dynamics.lean), [time integration](../lean/LastCycles/ProfileIntegral.lean) and [limits for mixed moments](../lean/LastCycles/MixedLimit.lean). Point masses follow from [inclusion and exclusion](../lean/LastCycles/Sieve.lean). [Path forest limits](../lean/LastCycles/ForestLimit.lean) and [opening a cycle](../lean/LastCycles/OpenPerimeter.lean) give the Catalan constant. The source and theorem names are in the [alignment metadata](../lean/palomar/LastCycles/formalization.yaml).

## Mathematical scope

The numbered claims use the intensity defined by the differential system. Proposition 5 uses `flowExists` for existence and `flow.unique` for uniqueness. [Uniqueness](../lean/LastCycles/UniqueFlow.lean) belongs to the implementation and is used by subsequent comparisons. The integral formula identifying this profile with the density from the offer process is an analytic calculation in the manuscript. The marked process approximation and the unconditional finite-size equivalents in Section 6 and equation (2) are outside Lean. In particular Theorem 10 takes the limit in $n$ before the large-exposure limit. The [finite tests](../checks/cycles.py) include an approximate numerical check of the degree-two triangle intensity against Ruciński and Wormald. They do not provide a certified decimal evaluation.
