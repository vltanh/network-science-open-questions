# Mathematical correspondence

The statement file is [Challenge](../lean/palomar/CriticalSlope/Challenge.lean). [Solution](../lean/palomar/CriticalSlope/Solution.lean) imports [the proof modules](../lean/CriticalSlope). [Comparator settings](../lean/palomar/CriticalSlope/comparator.json) list the public targets. The analytic and decision results apply to general product spaces. The paper supplies their geometric and probabilistic hypotheses for Poisson discs.

## Product plans

`Plan E T` is a finite horizon adaptive plan, with measurable fibres of the observed coordinate set. Agreement on the observed set fixes that set and the next query. Agreement at termination decides membership. `Drops E i` counts a change from occurrence to nonoccurrence when cell $i$ is resampled.

[Rotation](../lean/CriticalSlope/Rotate.lean), [adaptation](../lean/CriticalSlope/Adapt.lean), [changes](../lean/CriticalSlope/Changes.lean) and [decision](../lean/CriticalSlope/Decision.lean) prove Lemma 5 by measure preservation on products, splitting by the observed set and telescoping. The test event and the event being resampled may differ. No independence of the final queried set from the input is assumed.

## Intensity and lengths

[Poisson averages](../lean/CriticalSlope/Poisson.lean) handle a bounded sequence of conditional probabilities. The series derivative and the inequality for resampling use the exponential series, uniform summability on bounded sets and a mean value argument. Identification of the forward difference with addition of a uniform marked point uses Poisson conditioning in Section 3.

[Arm comparisons](../lean/CriticalSlope/Arms.lean) use separate inequalities for disjoint occurrence, gluing, vacancy and negative correlation. In the fixed radius case of Lemma 4 the annulus probability plays the role of $B$. [Shift sums](../lean/CriticalSlope/Shifts.lean) average the bound with exponent $-1/2-a$ along permutations of coordinate positions.

For unit cells [Observation](../lean/CriticalSlope/Rate.lean) specifies the entire count law and conditional cell probabilities, the removal and addition identities, event variance, query plans and arm inputs. The length is $n$, the upper comparison $u$ is a constant times survival at the top of the window, and $v>0$ is a variance floor. The distances on the torus come from the two coordinate directions and their reverses. Constants absorb fixed offsets and changes of scale. For a short distance use the trivial bound, and for a large one use the inequalities of Lemmas 4 and 6. The mean value argument in `window` does not assume a bound on the final slope.

## Marked radii

[Tests](../lean/CriticalSlope/Tests.lean) defines `Covered`. For class $R$ the force event is $G$, the tests are $H_i$, and each test plan depends on the annulus placement. The assumed event inclusions and positive association give the covariance lower bound. Put $d=w_R D_R$, take the normalising factor $b=v/(C_0\mu_R w_R)$ and use $c_R=C'R^2\mu_R$ with $C'$ sufficiently large. Then $bd=v A_R$, and Lemma 6 summed over locations gives the query budget $bc_R w_k$ per class $k$. Repeat placements evenly to use the common index set of size $n$, since each dyadic $R$ divides $n$. Use $c_R=0$ for classes under the fixed cutoff and bound their weights directly. The theorem `absorb` bounds the whole weighted sum using these tests and the tail hypothesis.

[Marked](../lean/CriticalSlope/Marked.lean) takes $X$ to index locations and $R$ to index classes. The real parameter $m$ in that file denotes the total marked volume $n^2\mu((0,M])$. The rate input is equation (9) of the manuscript in the form $|X|\sum D_k\le K f'(t)$, with a constant enlarged to cover the other uniform bounds as well. The tests, global query budgets, variance, nonnegativity and rate bound imply the response inequality. For `marked_power`, $l$ and $h$ are the endpoints of the intensity interval. The parameter $M$ in that theorem is a uniform constant for the cost and square root comparison. The mean value step allows a different product law at each interior intensity and requires one common function of the total count for the winding probability.

[Power](../lean/CriticalSlope/Power.lean) eliminates the length from the two inequalities in Section 5, proves the corresponding unmarked window theorem and derives divergence on the right from the resulting eventual bound. The theorem `vertical` uses excess as the argument of its function.

## Upper estimate and shortcuts

[Entropy](../lean/CriticalSlope/Entropy.lean) takes a power majorant $p=K r^{-b}$ and the larger of the supercritical arm probability and $p$ for $x$. The entropy input follows from Section 6 with $A$ enlarged. Thus the theorem optimises the truncated bound. The error from discarded marks is absorbed in the paper. [Shortcuts](../lean/CriticalSlope/Shortcuts.lean) proves the Taylor inequalities and the slope limit assuming the stated derivative, continuity, vanishing and inequalities for the fixed point. The susceptibility in this formula counts stations.

## Limits of the checks

The Lean theorems do not construct the planar or torus processes. The crossing inequalities, disjoint witnesses, truncation estimates, mesh convergence, winding tests, circuit replacement, marked volume of the arm exploration, percolation consequences and giant component limit are manuscript arguments. The Python tests exhaust vertex colourings at side lengths 3 and 4, use seeded larger grids, and compare the tangent formula with high precision bisection for a mixture of singleton and pair block sizes. These checks concern finite examples.
