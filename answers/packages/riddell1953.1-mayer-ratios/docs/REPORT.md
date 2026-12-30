# Consecutive Mayer coefficient ratios for repulsive gases

[Paper](paper.pdf) · [TeX](paper.tex) · [Challenge](../lean/palomar/MayerRatios/Challenge.lean) · [Solution](../lean/palomar/MayerRatios/Solution.lean) · [Comparator](../lean/palomar/MayerRatios/comparator.json) · [Metadata](../lean/palomar/MayerRatios/formalization.yaml)

## Statement correspondence

The signed connected graph integrals give the coefficients of the thermodynamic pressure. Their consecutive ratios obey a uniform error bound. The analytic continuation covers the convergence circle except at its negative real point.

The pair weight is $1-f$, where $f$ is measurable, even, takes values in $[0,1]$ and has positive finite integral. The definition `graphMayer` pins one label and sums signed connected graph integrals. The comparison with rooted weights is exact at every order. The orders in `graphRatio` are $n+1$ and $n+2$. The quantifiers place the constant and starting index before the dimension and the bond.

The analytic domain in `pressureContinuation` uses $(1+\operatorname{Re}z/|z|)/2^{35}$ for $z\ne0$. This equals the angular increment in Theorem A. The statement `uniqueSingularity` tests a local analytic function agreeing with the series on the interior side of the circle.

## Scope of the formal proof

The thermodynamic limit in Lean is taken along positive integer cube sides. The comparison for arbitrary positive real sides is in Section 2.1.

The formal endpoint proof uses the absolute series bound for the rooted trees. The text uses a half-space estimate. At the negative endpoint Lean uses divergence of a derivative, while the paper uses nonnegative Taylor coefficients.

The physical pressure on the longer positive interval cited from Michelen and Perkins and the comparison with hard rods in the discussion are background, outside these statements.

## Proof references

The names below are in `MayerRatiosChallenge`. The [route table](paper_routes.tsv) pairs each statement with its implementation. Each proof link points to the shared library. The comparator checks the solution against the self-contained statement file.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Main theorem, Section 2 | [`graphMayer_eq_mayer`](../lean/MayerRatios/Connected.lean#L56) | The signed graph coefficient equals the rooted tree expression at every order. |
| Main theorem, Section 2 | [`thermodynamic`](../lean/MayerRatios/Positive.lean#L16) | Grand pressure on integer cube sides, convexity and the ideal-gas bound. |
| Main theorem, Section 2 | [`pressureSeries`](../lean/MayerRatios/Positive.lean#L27) | The pressure agrees with the signed Mayer series through the positive endpoint. |
| Main theorem, Section 2 | [`graphRatio`](../lean/MayerRatios/Rods.lean#L56) | Uniform consecutive ratio bound for the connected graph integrals. |
| Main theorem, Section 2 | [`activityLaw`](../lean/MayerRatios/Activity.lean#L32) | The activity radius and the limit of the consecutive coefficient ratio. |
| Main theorem, Section 2 | [`consecutiveCoefficients`](../lean/MayerRatios/Consecutive.lean#L17) | Signs, consecutive ratios and the circle of convergence for the graph integrals. |
| Theorem A, Section 3 | [`pressureContinuation`](../lean/MayerRatios/Circle.lean#L17) | Holomorphic continuation of the pressure on the angular domain in physical units. |
| Theorem A, Section 3 | [`pressureSingularity`](../lean/MayerRatios/CircleSingular.lean#L54) | Obstruction to a local continuation at the negative real endpoint. |
| Theorem A, Section 3 | [`uniqueSingularity`](../lean/MayerRatios/Consecutive.lean#L32) | Exact characterization of the points of the circle admitting no local continuation. |
