# The finite matching criterion and the Lean statements

The [comparator](../lean/palomar/SpectralMatching/comparator.json) pairs statements in [Challenge](../lean/palomar/SpectralMatching/Challenge.lean) with proofs in [Solution](../lean/palomar/SpectralMatching/Solution.lean). The spectral result is [Theorem 12](paper.pdf#page=27). Its conclusion asserts positive perfect matching weight as well as bounds on the ratio.

## Matching sums

The finite type $V$ labels the vertices. For a deleted set $F$, **matchings** uses involutions fixing precisely $F$. The transpositions pair the other sites. **matchingWeight** orders $V$ by a bijection with a finite interval and takes the matrix entry only at the lesser endpoint of each pair. Symmetry makes the product independent of that order. Pairings with an absent edge have zero weight. Thus **partition** sums the weights of perfect matchings on the complement of $F$, and **nearWeight** sums this quantity over all unordered pairs of distinct deleted sites.

For $P_{ij}=r_i r_j W_{ij}$ with positive factors, **ratio_scale** gives $C_W(x,z)=r_xr_z C_P(x,z)$ from the product over paired vertices. For the uniform rescaling $W=dP$, **partition_scalar** counts the transpositions and **near_scalar** gives $R(P)=d R(W)$.

## Alternating paths

The recursion **bridge** starts at $x$ and at each move to $y$ uses weight $P_{x,\sigma y}$. It forbids the entire orbit just visited. At length zero it requires the current site to be the endpoint and outside the forbidden set. Thus an invariant forbidden set removes its orbits, and at positive length endpoints in the same orbit give weight zero. **bridge_reverse** reverses the walk while applying the involution to each site.

The proof of **switch_identity** recursively transfers the unmatched endpoint along the path. The forward sum fixes $x,z$ in addition to the deleted set, with length $n+1$. The reverse sum starts at $\sigma x$ and ends at $z$, with length $n$. At an intermediate site the other end of its matching edge supplies the next site in the forward walk. The factors exchanged between the matching and the path preserve their product. **positive_perfect** stops the walk at its first other fixed point and iterates the augmentation on the remaining fixed points.

**near_switch_bounds** takes uniform lower and upper bridge bounds for consecutive lengths as hypotheses. The reverse sum omits pairings containing $xz$. Its remaining matching weight is $Z(P)-P_{xz}Z(P-\{x,z\})$. Solving the two inequalities and summing over pairs gives equation (33). The spectral theorems establish the bridge hypotheses from matrix data.

## Collision estimates

For $Q=P\Pi$, **unrestricted** at $k$ is $Q^{k+1}$ and **walk** at $k$ is $Q^k$. **visits** sums weighted visits to a specified forbidden set. **repeats** counts pairs of visits to the same orbit by taking the first step and counting later returns to the initial orbit, together with all repeats in the suffix. The union bound **visit_bound** charges every excluded walk to at least one of these events.

The recursive **budget** at arguments $\ell,0$ is $B_\ell$ of Theorem 12. At arguments $k,i$ the first $i$ transitions are unrestricted and $k$ remain. The recursion skips the current time or charges a collision with gap $a+1$ and remaining length $k-a$. **budget_loss** uses the row and column sums of the outer transitions to take the smaller of their entry bounds. For $i=j=0$ distinct endpoint orbits make the charge zero.

**spectral_budget** uses $n=k+3$ for the forward length and $n-1=k+2$ for the reverse. The hypothesis $|V|t=1$ fixes the uniform entry. The spectral assumption bounds the sum of squares of $Pf$ by $\rho^2$ times the sum of squares of $f$ on the centered subspace. The proof bounds entries by **envelope**, using Cauchy–Schwarz and geometric contraction after centering a column. The test applies to nonnegative symmetric stochastic matrices even with diagonal entries. Only off-diagonal entries occur in matching products.

The shorter estimate **collision_loss** allows any forbidden set disjoint from the endpoints. **spectral_ratio** uses lengths $k+2,k+1$ and the bound $\epsilon^2\ge(\rho^2)^k\beta$ for the squared centered column norm. The statement assumes $\rho^2\le1$, so either sign of $\rho$ gives the same hypothesis.

## Scope of verification

The [audit](../lean/scripts/Audit.lean) allows propositional extensionality, classical choice and quotient soundness. The formal statements concern finite alternating walks, matching sums and the spectral tests in Section 3. The estimates in Section 2, including the uniform mean bound at slow degree growth, the sharpness constructions, the bipartite singular gap argument, the determinant and the overlap laws, use manuscript proofs. The finite Python checks test identities and examples. They do not bound the asymptotic remainders.

The [literature discussion](paper.pdf#page=1) distinguishes the deterministic criteria of Dagum and Luby, Kenyon, Randall and Sinclair, and Ebrahimnejad, Nagda and Oveis Gharan from estimates for individual edge marginals. [Section 2.12](paper.pdf#page=20) gives the overlap with earlier determinant formulas, including the dense consequence of Yi's preprint and Pouly's correction for weighted bipartite boards.
