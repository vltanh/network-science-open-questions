# Source interpretation and proof correspondence

In [Turán, §I, p. 439](https://real-j.mtak.hu/7297/), the graph and its complement have a common vertex set. Colour a pair red if it is an edge and blue otherwise. A monochromatic clique of order $k$ is a complete subgraph of that order in the graph or its complement. For positive $n$ the requested guarantee is $\max\{k:R(k,k)\le n\}$. The diagonal part of the [draft](paper.pdf) gives an upper bound on this guarantee by constructing avoiding colourings.

## Literature and comparison

[Erdős](https://doi.org/10.1090/S0002-9904-1947-08785-1) used random colourings and [Spencer, Corollary 2](https://doi.org/10.1016/0097-3165(75)90071-0) obtained the leading constant $\sqrt2/e$ by the local lemma. [Kozik and Shabanov](https://doi.org/10.1016/j.jctb.2015.09.004) traced recolourings in simple hypergraphs. A hyperedge for a clique consists of the pairs of that clique. Such hyperedges in a complete graph can share many pairs.

[Gu, Theorem 1.1 and §§2 to 3](https://doi.org/10.5281/zenodo.25225793) treats these intersections. In the normalization

$$
F_a(k)=\frac{e R(k,k+a)}{\sqrt 2\,2^{(k+a/2)/2}}-k-\tfrac12\log k,
$$

the preprint proposes $\liminf F_0(k)\ge\tfrac12\log(2\pi)-3$. Theorem 1 of the draft gives $F_a(k)\to+\infty$ for each fixed nonnegative integer $a$. Theorem 2 gives, for all sufficiently large $k$,

$$
F_a(k)>\log(\log_3 k-3\log_4 k)+C_a,\qquad
C_a=\tfrac12\log(2\pi)-2+\tfrac a2-
\left(\tfrac a2\right)^2\frac{\log2\,(2-\log2)}4.
$$

In particular $\log(\log_3 k-3\log_4 k)-\log_4 k$ tends to zero from below. In [Bradač’s preprint, equation (5) and Theorem 1.5](https://arxiv.org/pdf/2605.28793v3#page=3), the latter theorem gives a factor $2^{a/4-1}$ relative to the leading term here for fixed $a$. This exceeds one for $a\ge5$.

The December 2026 search covered diagonal and near-diagonal bounds, the local lemma, hypergraph colouring and random recolouring, including arXiv, GitHub, Hexagon, Zenodo and Palomar. It found no prior proof of the quantitative diagonal term in Theorem 2. The [catalogue](../../../questions/turan1941.1.json) distinguishes the [published upper bound](../../literature--turan1941.1.json) from [registered formal work](../../literature--turan1941.1--simultaneous.json) and [preprint claims](../../literature--turan1941.1--analytic-tests.json).

## Formal statements

The [Challenge](../lean/palomar/RamseyScan/Challenge.lean) gives its own definitions. The [Solution](../lean/palomar/RamseyScan/Solution.lean) uses [Defs](../lean/RamseyScan/Defs.lean) and [Bounds](../lean/RamseyScan/Bounds.lean). A variable is an unordered pair from `Fin n`. Red is `false` with target order $k$ and blue is `true` with target order $k+a$. A colouring satisfying `Avoids n k a` witnesses $R(k,k+a)>n$. The normalized statements apply to every sequence of forcing orders, including the least ones.

| Manuscript | Lean scope |
|:---|:---|
| §1, visits | [Scan](../lean/RamseyScan/Scan.lean) proves `scan_rule` and `no_birth` for arbitrary finite forbidden sets of each colour. Time ranks are distinct for the preservation theorem. |
| §§2 and 6, retained fragments | [Trace](../lean/RamseyScan/Trace.lean) selects causes with decreasing visit times. [Truncate](../lean/RamseyScan/Truncate.lean) prunes their closures. [Witness](../lean/RamseyScan/Witness.lean) proves `witness`, using a permanent variable in each forbidden set. It erases the retained root label by swapping it with `none`. |
| §3, multiplicity | [Geometry](../lean/RamseyScan/Geometry.lean) bounds the number of possible first pairs by $2^{L+1}-1$ and by $L(L+1)+1$ for omission budget $L$. The identity `old_identity` counts incidences with vertices already exposed. |
| §4, local queries | [Avoid](../lean/RamseyScan/Avoid.lean) proves `avoidance` for a finite weighted space with the stated local independence laws and the neighbourhood mass bounds. It proves `ideal_unblocked`, the generating-function calculation giving $e^{-y}$. The symmetry and coupling of the random trees are in the manuscript. |
| §5, series | [Moments](../lean/RamseyScan/Moments.lean) proves `moment_bound` at every depth, then `root_decay` for the tree sum multiplied by $e^{2k}$. The estimate $2$ in the parameter conditions allows this upper factor in place of the order of magnitude $\binom n2$. |
| §6, finite criterion | [Finite](../lean/RamseyScan/Finite.lean) proves rank injectivity, positivity of the weights, `finite_bound` and restriction to smaller orders. The average is a ratio of finite sums. Outside `Regular` the count is one, and otherwise it is the number of passing fragments of either colour. No late decisions appear in the tests. |
| Theorem 1 | [Lower](../lean/RamseyScan/Lower.lean) proves the asymptotic colouring and divergence deductions under `Enumeration`. The additive factor in `size` uses $k$ in place of $k+a/2$ with an arbitrary real constant. |
| §7 and Theorem 2 | [Growth](../lean/RamseyScan/Growth.lean) proves `growth_limits` and `growth_decay` for the stated varying parameters. It proves `growing_bound` at the exact floor, and `growing_offset` for every positive loss from $\log_4 k+C_a$, under `GrowthEnumeration`. |

### The conditional estimates

`Enumeration` and `GrowthEnumeration` bound the explicit average by a vanishing error and the root terms of the finite recurrence. They use colour probabilities, time interval probabilities and a permutation on the pairs. Section 6 relates these marks to the continuous scan. The former estimate permits an arbitrary fixed early cutoff and a fixed multiplicative constant. The latter fixes the early cutoff at $256(Y+1)e^Y$ with $Y=\log_3 k-3\log_4 k$, and uses $e^{2k}$ as the entire prefactor. The estimates count every passing fragment, even one that never arises from any late scan.

The intensity expansion, the probabilistic bounds on clique geometry, the local comparison with the symmetric tree, the integration of the witness histories and the resulting estimates (12) and (14) rely on the manuscript. They are outside the Lean proofs. Proposition 3, the high-probability assertion, is a manuscript result. A successful [comparator replay](../checks/replay.py) checks exactly the [listed statements](../lean/palomar/RamseyScan/comparator.json). It does not certify the counting estimates.

## Finite checks

[The finite program](../checks/finite.py) enumerates triangle traces on four vertices, fixing the first pair by symmetry. It considers all admissible cutoffs with a permanent pair in every triangle and all earlier split points. It checks the retained-fragment predicates using only the early states. A five-vertex example makes separate blocked visits request the same cause. The program checks the §6 average and computes the exact full-scan success probability on five vertices by grouping histories with the same current colouring and remaining edge set.

| Targets | Initial blue probability | Initial success | Full-scan success |
|:---|:---|:---|:---|
| $3,3$ | $1/2$ | $3/256$ | $12641/30720$ |
| $3,4$ | $2/3$ | $26464/59049$ | $57449/59049$ |

These finite examples illustrate the rule. The bounds in the draft leave the leading diagonal constant, the exponential growth rate and the exact general threshold unresolved.
