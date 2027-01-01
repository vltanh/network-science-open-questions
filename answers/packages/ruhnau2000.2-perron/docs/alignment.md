# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Broom/Challenge.lean) · [Solution](../lean/palomar/Broom/Solution.lean) · [Dependencies](paper_routes.tsv)

In namespace `Broom`, `Forest x p k m a s` is the inductive description of a forest attached to a parent of weight $p$. It records $k$ children of total weight $a$ and $m$ deeper vertices of total weight $s$. The constructor requires the local inequality at each attached vertex. The graph application sets $p=1$, $k=d$, $m=n-1-d$, $a=\lambda$ and $s=S-1-\lambda$.

## Normalization and equality

A peak has weight one and every other vertex has weight at most one. Its total weight $S$ determines both objectives. The graph statements apply to any vertex in sum normalization and to the total deficit in maximum normalization. The proofs compare the mass forced by the branches of a spanning tree and the path recurrences. Equality specifies all the edges through the neighbour sets and a partition into the root, leaves and handle.

## Compared statements

The [comparator](../lean/palomar/Broom/comparator.json) uses the namespace `BroomChallenge`. The solution terms refer to the proof modules in `Broom`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `perronExists` | The maximum of the adjacency quadratic form on the nonnegative unit sphere gives a positive eigenvector of a finite connected graph. |
| Lemma 1 | `perronDominates` | The Perron eigenvalue dominates the norm of every adjacency eigenvalue, including the complex ones. |
| Lemma 1 | `perronUnique` | On a connected graph all positive eigenvectors are positive multiples of each other with the same eigenvalue. |
| Lemma 2 | `peakForest` | Shortest-path parents give a rooted forest containing every root edge. |
| Lemma 2 | `peakRadius` | Bounds at a peak and the equality graph for the degree inequality. |
| Lemma 2 | `graphRootData` | A connected graph at a normalized peak meets the scalar optimization hypotheses. |
| Lemma 2 | `tinyOrders` | A singleton and an edge have constant normalized weights. |
| Lemma 3 | `merge` | Subadditivity from antitone increments and a zero initial value. |
| Lemma 3 | `strictMerge` | Strict decrease of the increments forces strict subadditivity for positive inputs. |
| Lemma 4 | `pathClosed` | The rational path formulas in the parameter q. |
| Lemma 4 | `pathBoundary` | The limiting path formulas at the spectral boundary. |
| Lemma 4 | `pathIncrements` | The path sequences increase with nonincreasing increments. |
| Lemma 4 | `pathProfile` | The path recurrences supply the profile and the strict concavity of its gain. |
| Lemma 5 | `tree` | Both weight bounds by forest induction for a nonnegative subadditive profile satisfying the path recursions. |
| Lemma 5 | `pathTree` | Canonical path comparisons for the first layer and total mass. |
| Lemma 6 | `costs` | First layer and deeper mass for antitone gain increments and a subadditive minorant of the path tail. |
| Lemma 6 | `pathDeterminant` | The determinant identity for path polynomials, with both indices shifted by one. |
| Lemma 6 | `deepIncrement` | Consecutive differences of the deeper mass. |
| Lemma 6 | `tailSubadditive` | The deeper cost has decreasing increments and is subadditive above the spectral cutoff. |
| Lemma 6 | `rootCosts` | A normalized root with degree k+1 and m deeper vertices. |
| Lemma 6 | `strongRootCosts` | The exact finite-path lower bound beyond the first layer. |
| Lemma 7 | `pathAntitone` | Each finite mass is nonincreasing in the spectral parameter. |
| Lemma 7 | `pathDerivative` | The omitted depth gives the positive term in the derivative estimate for every nonempty path. |
| Lemma 8 | `slope` | Positive derivative from the displayed scalar inequalities with $z=q^j$ and $\ell=j+1$. |
| Lemma 9 | `degreeSixRoot` | The degree-six secular equation has a unique root in the indicated interval. |
| Lemma 9 | `feasibleIncreasing` | The finite cost is strictly increasing from the root onward. |
| Lemma 9 | `degreeSixBound` | Degree six in the normalized forest model, including the spectral parameter forced by equality. |
| Lemma 10 | `limitCost` | Exact identity in the variable $q$. |
| Lemma 11 | `pathLimit` | Pointwise convergence of the path weights at every spectral parameter above two. |
| Lemma 11 | `degreeSixUpper` | Comparison with the endpoint and the limiting profile. |
| Lemma 11 | `degreeSixLimit` | The degree-six roots and normalized centralities converge by comparison at the fixed endpoint. |
| Lemma 12 | `upperAtNine` | At order nine the broom beats the star. |
| Lemma 12 | `smallRadius` | The weak cost excludes a nonempty deeper layer at small spectral radius. |
| Lemma 12 | `degreeSevenEight` | Degree seven and eight cannot minimize the mass. |
| Lemma 12 | `uniformComparison` | Uniform comparison between consecutive path lengths, from length three. |
| Lemma 12 | `lowDegree` | The low-degree bound above the cutoff. |
| Main theorem | `starOptimum` | For orders through eight the star bound forces a full first layer. |
| Main theorem | `broomOptimum` | From order nine the degree-six cost is optimal, with both the degree and the spectral parameter forced by equality. |
| Main theorem | `graphStar` | The sharp mass inequality and the star equality case for orders through eight. |
| Main theorem | `graphBroom` | The sharp mass inequality and equality characterization on connected graphs from order nine onward. |
| Main theorem | `starAttainment` | The star realizes the short-order extremum. |
| Main theorem | `broomAttainment` | The explicit five-leaf broom is connected and realizes the claimed cost. |
| Main theorem | `normalizePeak` | Conversion between peak and sum normalization, including the sum of deficits. |
| Main theorem | `starShare` | Sharp bound at every labelled vertex in sum normalization through order eight. |
| Main theorem | `broomShare` | Sharp bound at every labelled vertex in sum normalization from order nine. |
| Main theorem | `starDeficit` | Maximum sum of deficits under peak normalization through order eight. |
| Main theorem | `broomDeficit` | Maximum sum of deficits under peak normalization from order nine. |
| Lemma 14 | `radiusStability` | Total mass close to four implies spectral radius close to 5/2 at large order, uniformly on feasible root data. |
| Lemma 15 | `firstForkGap` | The first fork forces a gap from four in terms of the weight at that vertex. |
| Theorem 16, Theorem A | `forkStability` | Near the optimum, either the graph is a broom or its first fork recedes beyond any fixed depth. |
| Theorem 16, Theorem A | `peakStability` | The weights converge in absolute sum, including the mass beyond the specified prefix and the omitted part of the infinite ray. |
| Theorem 17, Theorem A | `eventualBroom` | Only the rooted broom has total mass at most four at sufficiently large order. |
| Lemma 18 | `forkAttainment` | The explicit connected graph realizes a forked broom with its peak at the root. |
| Lemma 19 | `forkCost` | A pair of terminal leaves gives total weight below four plus the exponential correction. |
| Lemma 19 | `forkLimit` | The scaled excess over four tends to 128 uniformly for rooted forked brooms. |
| Lemma 20 | `otherForkBound` | If the first fork lies deep in the handle and the graph is not a forked broom then the mass exceeds the exponential cutoff near spectral radius 5/2. |
| Theorem 21, Theorem B | `forkInterval` | At every order from 64 the intervals up to four and just above four characterize the best and second best shapes. |
| Theorem 21, Theorem B | `secondExtremum` | The short interval above four characterizes the forked broom at sufficiently large orders. |
| Theorem 21, Theorem B | `runnerUp` | Comparison on different vertex sets of the same sufficiently large cardinality, with an exact equality criterion. |

## Stability and second place

For a requested radius and an error tolerance, `peakStability` controls the prefix error and the unmatched tail mass on both graphs at once. The prefix can be longer than the requested radius. The interval in `forkInterval` starts strictly above four. The theorem applies for every $n\ge64$ and characterizes the forked broom without comparing graphs on a common labelled set. The statement `runnerUp` compares different vertex types of equal cardinality for all sufficiently large orders.

The [dependency audit](../lean/scripts/Audit.lean) follows the numbered results. The [finite checks](../checks/compare.py) are independent of the Lean proofs.
