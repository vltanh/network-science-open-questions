# When do repulsive gases admit a real symmetric matrix representation?

[Paper](paper.pdf) · [TeX](paper.tex) · [Challenge](../../lean/palomar/GapMatrices/Challenge.lean) · [Solution](../../lean/palomar/GapMatrices/Solution.lean) · [Comparator](../../lean/palomar/GapMatrices/comparator.json) · [Metadata](../../lean/palomar/GapMatrices/formalization.yaml)

## Statement correspondence

A negative Hankel direction excludes real symmetric tridiagonal representations for a hard core with an excluded shell. Monotone repulsion in the nearest-neighbour range gives a positive moment formula. Universal reality of the partition zeros is equivalent to midpoint log concavity of the gap weight.

The sequence is $M_n=(-1)^n(n+1)b_{n+1}$. The forbidden distances are $[0,3)\cup[4,6)$. The statement `negativeSquare` gives a negative quadratic form, and `gapNoJacobi` works with the first column of matrix powers even without bounds on the entries.

In `Thresholds` the law of the minimum allowed gap is supported on $[a,2a]$ and reaches arbitrarily close to $a$. The moment formula specifies a continuous strictly decreasing function. `JacobiModel` uses uniform norm bounds on finite principal blocks. The univariate series in `realZeros` is integrated against arbitrary finite nonnegative Borel measures. The statement `sixSiteObstruction` constructs facing triples of sites, and `intervals` treats ordinary Lebesgue measure on a union of at most six intervals.

## Scope of the formal proof

The formal definition of the monotone interaction starts from a probability law on exclusion distances. The right-continuous cumulative function is the pair weight. Lengths are normalized to a unit core in the external field tests.

Lean uses midpoint log concavity. The text gives the equivalence with convexity of the extended gap energy. Lean bounds all finite principal blocks. The passage to a bounded operator and the entry limits from the theorem of Denisov and Rakhmanov are in the text.

The thermodynamic limit uses integer interval lengths. The passage to arbitrary lengths is by containment.

## Proof references

The names below are in `GapMatricesChallenge`. The [route table](paper_routes.tsv) pairs each statement with its implementation. Each proof link points to the shared library. The comparator checks the solution against the self-contained statement file.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Main theorem, Section 2 | [`graphMayer_eq_mayer`](../../lean/MayerRatios/Connected.lean#L56) | The signed graph coefficient equals the rooted tree expression at every order. |
| Main theorem, Section 2 | [`thermodynamic`](../../lean/MayerRatios/Positive.lean#L16) | Grand pressure on integer cube sides, convexity and the ideal-gas bound. |
| Main theorem, Section 2 | [`pressureSeries`](../../lean/MayerRatios/Positive.lean#L27) | The pressure agrees with the signed Mayer series through the positive endpoint. |
| Main theorem, Section 2 | [`shellPressure`](../../lean/MayerRatios/MatrixFailure.lean#L20) | The exact pressure equation for a core of length three and an excluded shell. |
| Main theorem, Section 2 | [`negativeSquare`](../../lean/MayerRatios/MatrixFailure.lean#L28) | Negative direction of the Hankel matrix for the forbidden shell. |
| Main theorem, Section 2 | [`noSymmetricPowers`](../../lean/MayerRatios/MatrixFailure.lean#L35) | The sequence cannot consist of moments of a symmetric linear map. |
| Main theorem, Section 2 | [`gapNoJacobi`](../../lean/MayerRatios/Tridiagonal.lean#L46) | Obstruction for any real symmetric tridiagonal array, including unbounded entries. |
| Theorem A, Section 3 | [`monotoneMoments`](../../lean/MayerRatios/MonotoneMoments.lean#L30) | The moment integral on a strictly decreasing curve for monotone gap weights. |
| Theorem A, Section 3 | [`monotoneHankel`](../../lean/MayerRatios/MonotoneMoments.lean#L41) | All the Hankel tests are strictly positive for nonzero polynomials. |
| Theorem A, Section 3 | [`monotoneJacobi`](../../lean/MayerRatios/MonotoneMoments.lean#L48) | Orthonormal polynomials give a bounded symmetric tridiagonal representation. |
| Theorem A, Section 3 | [`monotonePressure`](../../lean/MayerRatios/MonotonePressure.lean#L55) | Analytic continuation of the pressure to the plane cut at the negative activity edge. |
| Theorem B, Section 4 | [`realZeros`](../../lean/MayerRatios/RodsZeros.lean#L17) | Universal real-rootedness is equivalent to log concavity of the gap probabilities. |
| Theorem B, Section 4 | [`intervals`](../../lean/MayerRatios/IslandTest.lean#L29) | Uniform activity on unions of at most six intervals tests convexity of the gap cost. |
| Theorem B, Section 4 | [`sixSiteObstruction`](../../lean/MayerRatios/FacingTriples.lean#L14) | An explicit pair of facing triples detects any failure of midpoint log concavity. |
