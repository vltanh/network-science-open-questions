# Correspondence between the hard-sphere paper and its checks

The [paper](paper.pdf) treats the continuum gas. The [Lean challenge](../lean/palomar/MayerRatios/Challenge.lean) isolates implications about sequences, differential inequalities, pressure bounds and finite virial tests. The [solution](../lean/palomar/MayerRatios/Solution.lean) imports these results from the [library](../lean/MayerRatios). The [shared definitions](../lean/MayerRatios/Defs.lean) fix signs and normalizations. Each implication has its own hypotheses. The geometric, statistical-mechanical and analytic arguments supplying those hypotheses belong to the paper.

## Activity and the negative singularity

Set $C=|A|$, $r=CR_M$ and $v_n=(-1)^n(n+1)R_M^n b_{n+1}$. Lean uses `normalized R b` with $R=R_M$. The root-limit hypothesis `sharp` asks for an index $n>0$ with $v_n>e^{-\delta n}$ for each $\delta>0$. The joining inequality makes this sufficient for subexponential loss.

| Lean declaration | Mathematical content |
|---|---|
| `scale_bound` | Under positivity, the unit cap, joining, sharpness and the cut inequality of Lemma 5, some $K/3<j\le K$ has $-\log(v_j)/j\le(6\log(K+1)+5)/K$. This is the upper estimate on the growth constant in (1.3) after normalization. |
| `log_square_loss` | Under the same assumptions, $-\log v_n$ is at most $(1+\log n/\log(3/2))(6\log(n+1)+5)$. |
| `mixture_window` | For a capped positive mixture of $x^k(1+t x)^m$ with $0<t\le1$, both inequalities between adjacent coefficients hold up to the small-$m$ mass and an explicit geometric error. The proof includes the support endpoints. |
| `mayer_ratio` | For `t` equal to $\tau r$ and `a` equal to $h_{k,m}r^k$ in Lemma 7, the mixture, a geometric bound on the small-$m$ mass, positivity, the unit cap, joining and sharpness imply $b_{n+2}/b_{n+1}\to-1/R_M$. |
| `critical_mass` | A nonnegative sequence with no positive radius beyond one and the quadratic and cubic coefficient bound satisfies (4.1) at every cutoff. Use $f_j=(j+1)v_j$, $a=2r$ and $b=\alpha r^2$. |
| `susceptibility` | Given divergence and $\chi'\le 2\chi^2+\alpha x\chi^3$, the eventual inequality $1\le(r-x)\chi(x)^2(2\alpha r+\delta)$ holds for every $\delta>0$. With positive $\alpha,r$, this gives (1.5). |
| `edge_bound` | Given $0<Q_0\le U$, $Q_0'=U$ and (4.6) on a left interval, $Q_0$ stays bounded and $(r-x)U(x)^{d+1}$ has an explicit bound in terms of the same constant. This is the unbounded-$U$ case in Section 4. |

Sections 2 and 3 derive the joining, cut and mixture hypotheses from labelled trees and continuum integrals. The rate of the ratio, estimates on higher differences and the domain of analytic continuation use further arguments there. Section 4 gives the marked branching count, the cavity and contact identities, the translation estimate, bounds on pressure tails and the implications for the inverse series.

## High activity and local order

| Lean declaration | Mathematical content |
|---|---|
| `encode_errors` | The integers $\lfloor k d_e\rfloor$ on recorded edges cost at most $k\sum d_e$. Adding $2/k$ to the rounded offsets leaves slack greater than $1/k$ in (8.7). |
| `layer_peak` | If the outside strips have offsets at most $\epsilon$, every layer offset is at most the mean $v$ plus $8v/h+\epsilon$ and the variation on the inner layers. This is the estimate used in (8.10). |
| `block_cost` | A total budget for the means of basal and sloping offsets and a bound on the increase from replacing the basal means by maxima control $\sum_D3(M-1)\log\alpha_D$ in the upper integral. |
| `pressure_limit` | For $Q(t)=p(t)/\sqrt2-t+3\log t+3$, $g(k)=\gamma_k$ and $k(t)=\lfloor t^{1/12}\rfloor$, use the bounds at the current index, eventual lower comparisons at fixed index and the larger-block comparison. The conclusion gives a common limit and error bounds inherited from the comparisons. |
| `secant_bound` | A supporting slope of $f=p/\sqrt2$ and the bounds on $f(s)-s+3\log s$ at $s=t,t(1\pm u)$ give a quantitative bound on $t(1-\rho/\sqrt2)-3$. |
| `density_limit` | Convergence of $f(t)-t+3\log t$ suffices for the density limit for every eventual selection of supporting slopes. |

Sections 5 to 8 prove the spatial and entropy estimates that the last comparisons require. The local Kepler inputs are specified in Lemma 9. The argument uses the geometric rigidity theorem of Friesecke, James and Müller. The contact polytopes allow varying stacking signs and distinct horizontal and sloping offsets. Section 11 proves the stationary and Gibbs fit estimates. The Lean library does not model continuum packings, Gibbs laws or the thermodynamic limit.

## Virial coefficients

| Lean declaration | Mathematical content |
|---|---|
| `residual_bound` | Finite summation by parts controls the cost of replacing increments by increments of the running maximum in Section 9. Lean uses indices starting at zero for weights attached to the first through last increments. |
| `weighted_to_mean` | Convergence of $\sum_{j\ge1}(a_j-c)/j$ implies convergence of the Cesàro mean to $c$. Lean indexes the input as $a_{i+1}$ for $i\ge0$. |
| `interval_bound` | A finite Cesàro limit gives uniform $o(N)$ error in all sums over intervals ending at $N$, after subtracting the interval length times that limit. |
| `entropy_tangent` | In the proof of (10.8), if the tested density fraction $x$ exceeds the attained fraction $y$, a supporting line for $yK(y)$ and the pressure inequality imply $D\ge h+\log x+K(x)-1$. Use $h=3\log d+G$ and `T` equal to $t+\log\nu$. |
| `deficit_tail` | The low-order inputs, convergence of the logarithmic correction and the entropy upper bound on its sum imply a tail deficit greater than $0.386$ in Corollary 16(a). |
| `negative_tail` | At $x=(36/37)^3$ the finite lower bounds and the probe sum bound imply a negative tail greater than $0.020$, given convergence of that tail. |

In `deficit_tail` and `negative_tail` the input `B` denotes $\widehat B_n=B_n/(\pi/6)^{n-1}$. The definitions multiply by the close-packing fraction to the required power. The order-five and order-six inputs in part (a) come from [Theorem 1 of the sign manuscript](https://github.com/vltanh/network-science-open-questions/blob/27dfe2dd311a3197395f08d3507269cf206ad0fa/answers/packages/riddell1953.3-virial-signs/docs/paper.pdf). Part (b) takes only the order-five input from that manuscript. Its lower bounds at orders six through eight are hypotheses. Section 9 supplies the analytic inversion and Tauberian estimates under real analyticity. Section 10 derives the entropy bound by a Gaussian strip inequality with a derivative estimate. The inversion argument for (10.8) handles the alternative of a positive pressure singularity. The numerical targets for a converging sum at the probe density concern the case where this density is reached.

## Reproduction and independent checks

Run the [verification commands](../README.md#verification) from the package root. Python uses exact integers and rational arithmetic.

* [Trees](../checks/trees.py) exhausts labelled graphs on up to five vertices, comparing signed connected sums to the tree and level descriptions. Cyclic exclusions check the partition ratios, cavity relations, level recursion, mixture counts and branching inequalities. Hard rods test the continuum normalization against exact coefficients through index 40.
* [Projections](../checks/projection.py) tests the low-order identities by composition, checks the diameter gains by rational powers and bounds $CR_M$ by a rational comparison on a grid in $Q_0$. The geometric inequality in Section 4 and the order-five upper bound of the sign manuscript are inputs. The activity estimate $CR_M<3/5$ uses this computation outside Lean.
* [Geometry](../checks/geometry.py) tests the cubic and hexagonal stars in integer coordinates, the ranks for the cells and sample periodic contact matrices, periodic balances and margins in the shell estimate. These finite checks do not establish the growing-patch estimates.
* [Entropy](../checks/entropy.py) compares the trace moments printed in Proposition 15 to a spatial recurrence and modular Fourier averages on a torus of side 32. Pairwise coprime moduli with product above twice the absolute bound distinguish the signed values. Rational enclosures of Gaussian integrals, exponentials, logarithms, arctangents and square roots test the entropy, fourth coefficient and tail arithmetic. Inputs at orders five through eight have the same status as in the paper.
* [Replay](../checks/replay.py) runs the [axiom audit](../lean/scripts/Audit.lean) and the [comparator](../lean/palomar/MayerRatios/comparator.json) on fresh exports from a trusted Lean build. The permitted proof axioms are `propext`, `Classical.choice` and `Quot.sound`. The challenge placeholders are confined to the statement side.
