# Statement correspondence

The [manuscript](paper.pdf) treats the hard-sphere signs in Theorem 1, perturbations in Theorem 11 and a sign change for a family of soft repulsions in Theorem 13. The [challenge](../lean/palomar/VirialSigns/Challenge.lean) imports the [definitions](../lean/VirialSigns/Defs.lean). The [solution](../lean/palomar/VirialSigns/Solution.lean) imports the proofs. Comparator targets belong to `VirialSignsChallenge` and library results to `VirialSigns`.

**Scope.** Lean proves inequalities for the actual finite-measure kernel integrals, identities for finite sums, and consequences of specified hypotheses. The physical graph expansions, their geometric interpretations and the input enclosures for the scalar quantities use the arguments in the manuscript and the separate programs. In particular the hypotheses of `virial_signs` include contact identities and bounds on geometric diagrams. The comparator alone does not establish the physical signs.

## Contact and lens estimates

The graph has two fixed particles at contact. In the manuscript $j$ counts the other particles and $G_j$ is the contact integral corresponding to order $j+2$. The integration measure is ordinary volume in diameter units multiplied by $3/(4\pi)$. On the lens of the unit balls at the fixed particles the measure has mass $p=5/16$.

| Target | Interpretation |
| --- | --- |
| [`spoke_image`](../lean/VirialSigns/Spokes.lean) | The signed sum over choices hitting all labels in $D$ vanishes unless the available labels are exactly $D$. For Lemma 3 give each leaf end a label in $D$ and use labels outside $D$ on interior vertices. |
| [`leaf_sum`](../lean/VirialSigns/Spokes.lean) | With $D$ nonempty, subtract selections using only one of the disjoint sets of root spokes. |
| [`block_sum`](../lean/VirialSigns/Spokes.lean) | In the block case the sets represent the available attachment vertices at each root. The signed sum for nonempty choices with distinct attachments is $\xi-m$. |
| [`triangle_bounds`](../lean/VirialSigns/Triangle.lean) | Proposition 5, equation (3.4). For any finite measure and symmetric measurable $W$ valued in $[0,1]$, bound the triangle moment using mass, pair and wedge moments. |
| [`clique_lower`](../lean/VirialSigns/Clique.lean) | Equation (4.1). The four-point integral is bounded below by $T^2/Y-pR+R^2/Y$ if $Y>0$. The proof pairs the two assignments of the marked pairs, then uses [weighted Cauchy inequalities](../lean/VirialSigns/Bounds.lean). |
| [`chord_ratio`](../lean/VirialSigns/Chords.lean) | Section 7.4. A polynomial certificate gives the contracted-chord comparison on $[1,\sqrt3]$ using $.01849$ for the upper bound on the separated mass at contact. The geometric contraction and the estimate at contact are manuscript arguments. |

For the physical specialization, `W` is the indicator of distance less than one. The definitions `pair`, `wedge`, `triangle` and `clique` integrate over the lens to give $Y,R,T,M_{44}$, respectively. The abstract estimates allow atomic measures and soft bonds as well. The graph decomposition leading to the integral formulas uses the strict hard core.

## Cap compensation and cancellation

The [cap estimates](../lean/VirialSigns/Caps.lean) use bounded measurable fields on finite spaces. The physical domains are the close pairs from opposite caps and the part of the exterior within distance two of at least one root. Outside this truncation the integrands vanish.

| Target | Interpretation |
| --- | --- |
| `cap_bound` | Lemma 9. For a marked pair with overlap volumes $(q,u,v,w)$, bound the reciprocal multiplicity polynomial together with $\tau$ times the outside volume, for $\tau=13/50$. |
| `exterior_gap` | For distances ordered by proximity to the roots, use the lower estimate on the close pairs in the triple intersection to bound $h^2-\delta(t)-M_U$. |
| `coupled_integrals` | The mass transfer, the exact difference identity for $\Delta\mathsf M$ and the clique marking bound are hypotheses. Integration gives the compensation estimate with the clipped field $\min(h,\tau)$. The mean and gain use both orderings and become $\mathcal H,\mathcal G$ after reflection. |
| [`cancellation`](../lean/VirialSigns/Signs.lean) | Reduce the fourth connected contact coefficient by cancellation of $12M_{42}$. The hypotheses bound the adjacent and opposite cycle costs and give the compensation estimate. |
| [`virial_signs`](../lean/VirialSigns/Signs.lean) | The lens kernel, scalar enclosures, marking, chord, triple and compensation bounds, and contact formulas give $0.1096<\widehat B_5<0.1126$ and $\widehat B_6>0.01$. The proof invokes the integral triangle and clique bounds. |

In the last target `A₀` is the scalar $Y((1-\chi)\delta)$, distinct from the region with the same subscript in the manuscript. The names `A P S Z` denote the moments $\mathsf A,\mathsf P,\mathsf S,\mathsf Z$ at $U$, and `H G E D` denote $\mathcal H,\mathcal G,\mathcal E,\mathsf D$. The value `dM` is $\Delta\mathsf M$. The variables `gain` and `loss` are the positive and negative masses from induced cycles before the clique terms. The hypotheses `h₅` and `h₆` use the normalization $\widehat B_n=B_n/B_2^{n-1}$.

## Activity coefficients

The [renewal recurrence](../lean/VirialSigns/Mayer.lean) uses $u_0=1$ and $u_{n+1}=\sum_{i=0}^n w_{i+1}u_{n-i}$ with nonnegative weights. Section 10 identifies these weights by splitting Penrose trees. It derives the diagonal identity for pressure by Lagrange inversion. Bounds on extensions by an additional level give the continuation inequality (10.4).

| Target | Interpretation |
| --- | --- |
| `renewal_supermultiplicative` | $u_m u_n\le u_{m+n}$ for all indices. |
| `renewal_lower` | A finite sum of $w_i/a^i$ reaching one propagates an initial lower bound $ca^j$. |
| [`renewal_iff`](../lean/VirialSigns/Series.lean) | At every $x\ge0$ the series for $u_j x^j$ converges exactly when the partial sums for the weights at $x$ are uniformly below one. |
| [`weights`](../lean/VirialSigns/Diagonal.lean) | Compute $w_1$ through $w_5$ in terms of the finite diagonal, assuming its first two values $1,5/8$. |
| [`layer_bounds`](../lean/VirialSigns/Layer.lean) | Sections 10.2 and 10.3. Take `W` to be separation and `e` the excess difference $E-E_B$. Given the volume identity $S=x^3$, the bound from counting close pairs and the scalar rearrangement bounds, prove the pair and triple estimates, including the lower bound for $E-E_B$. |
| [`layer_recurrence`](../lean/VirialSigns/Layer.lean) | The weight inequalities for final levels of size one ($s$), at least two ($t$) and at least three ($T$) imply (10.4). The geometric argument and integration yielding these weight inequalities use the manuscript. |
| [`mayer_from_diagonal`](../lean/VirialSigns/Diagonal.lean) | Assume the recurrence for $u_j=(-1)^j(j+1)b_{j+1}/V^j$, $V>0$, nonnegative weights, the final level estimates and the low diagonal data. Then $(-1)^j(j+1)b_{j+1}\ge (7/16)(25V/16)^j$ at every $j$. The proof uses `layer_recurrence` and verifies the finite lower bounds in millionths. |

## Perturbations and inverse powers

| Target | Interpretation |
| --- | --- |
| [`bond_cover`](../lean/VirialSigns/Cover.lean) | Lemma 12. A Boolean subset-sum bound implies the multi-affine bound throughout the cube of bond values. |
| [`cover_dual`](../lean/VirialSigns/Cover.lean) | A packing with load at most one on every allowed support gives a lower bound on the total mass of an admissible cover. |
| [`stable`](../lean/VirialSigns/Cover.lean) | The numerical conclusion of Theorem 11, assuming the Taylor bound, reference lower bound and bound on signed mass change. The analytic estimates in Section 11 include the applications to hard cutoffs and inverse powers. |
| [`spectral_tail`](../lean/VirialSigns/Soft.lean) | For real eigenvalues with multiplicities bounded below by $m>0$, a weighted square sum $S$ gives an absolutely convergent cubic sum of modulus at most $S\sqrt{S/m}$. Section 12.3 applies this at $m=25$. |
| [`soft_transition`](../lean/VirialSigns/Soft.lean) | Given $B=6D-3C-K$, $0\le K\le D$, bounds outside $[4.5,6.75]$, differentiability and the slope and value estimates, $B$ has a unique zero between $5.45995$ and $5.45996$ with the specified signs on $k>3$. Here $B=F_4(g)$ and $s$ is its derivative. The integral identities and numerical hypotheses use Section 12. |

## Reproduction

The [commands](../README.md#verification) use assertions in the numerical programs. Keep Python optimization and the C++ macro `NDEBUG` disabled.

* [`identities.py`](../checks/identities.py) verifies the spoke formulas by deleting each vertex on graphs through order six. It checks the connected profiles, induced four-cycle cancellation, radial identities, level inequalities, renewal bounds, rational substitutions, and the primal and dual certificates for the marked tree covers. All these tests use integer or rational arithmetic.
* [`geometry.cpp`](../checks/geometry.cpp) implements the three-ball volume and sector formulas, integrates the cap and exterior bounds on a grid and checks the envelope and chord inequalities. It uses directed rounding on a lattice with denominator $2^{54}$ and integer comparisons for branch decisions and square roots.
* [`angular.py`](../checks/angular.py) encloses the other entries of Table 1. Arb handles arithmetic and Gaussian nodes. Sections 8 and 9 justify the angular tails and the absolute integration allowance of $10^{-10}$ per specified scalar.
* [`soft_sweep.py`](../checks/soft_sweep.py) computes the interval estimates over exponents in Section 12.2. [`soft_value.py`](../checks/soft_value.py) evaluates the bounds at $5.45996$ using Gaussian radial quadrature and a spherical-harmonic trace with a certified tail. These computations are independent of the hard-sphere calculations.

The [archive](../submission.zip) is checked against the Lean sources and rebuilt after extraction against the pinned dependencies. The [audit](../lean/scripts/Audit.lean) rejects dependencies in the solution and its library beyond propositional extensionality, classical choice and quotient soundness. The [replay](../checks/replay.py) compares fresh exports with Lean, Nanoda and verified Con-Ron.
