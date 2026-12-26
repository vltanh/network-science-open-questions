# Source interpretation and proof correspondence

[Turán, §I, p. 440](https://real-j.mtak.hu/7297/) considers a simple graph $C$ in which every choice of $d$ distinct vertices includes adjacent vertices. In the [draft](paper.pdf) the ordered graph is $G$ and the source graph is $C=\overline G$. The [definitions](../lean/OrderedFlags/Defs.lean) make `Counterexample d t n` the existence of a simple graph on `Fin n` with no independent set of size $d$ and no clique of size $t$. This is precisely $R(d,t)>n$. For $d<n$ the assertion disproves a guarantee of order $t$. It makes sense for all $n$, including $n=0$.

## Statements

[Challenge](../lean/palomar/OrderedFlags/Challenge.lean) contains its definitions. [Solution](../lean/palomar/OrderedFlags/Solution.lean) uses the [proof modules](../lean/OrderedFlags/). The [metadata](../lean/palomar/OrderedFlags/formalization.yaml) maps the comparison targets to the manuscript.

| Manuscript | Lean proof |
|:---|:---|
| Theorem 1 | [Ratio](../lean/OrderedFlags/Ratio.lean), `ratio_bound`. The nonnegative integer $n$ satisfies the inequality with denominators cleared. The value `max 1 (Nat.log 2 (t / D))` agrees with $\lfloor\log_2\max\{2,t/D\}\rfloor$, since powers of two are integers and `Nat.log 2 0` is zero. |
| Lemma 3 | [Clique](../lean/OrderedFlags/Clique.lean), `clique_bound`, over any field. |
| Lemma 4 | [Geometry](../lean/OrderedFlags/Geometry.lean) counts compatible rows. [Variance](../lean/OrderedFlags/Variance.lean) proves the first and second moment bounds and `poor_bound` for natural weights. [Spread](../lean/OrderedFlags/Spread.lean) uses centered squares on the support avoiding zero. |
| Theorem 5, sequence count | [Mass](../lean/OrderedFlags/Mass.lean) proves weight monotonicity, the slice bound and decrease per successful test. [Branches](../lean/OrderedFlags/Branches.lean) bounds the extension classes. [Potential](../lean/OrderedFlags/Potential.lean) gives the sum inequality. [Streams](../lean/OrderedFlags/Streams.lean), `stream_bound`, counts functions from `Fin t`, including repeated flags. The set of flags in a prefix determines eligibility of future positions. |
| Theorem 5, graph criterion | [Criterion](../lean/OrderedFlags/Criterion.lean), `finite_criterion`. Each fixed $t$-subset of positions is read in increasing order. A union bound by finite counting produces a sample, whose complement is the required graph. |
| Lemma 6 | [Uniform](../lean/OrderedFlags/Uniform.lean), `uniform_bound`, constructs the field of order $2^m$ and proves the binomial and power estimates. |
| Theorem 7 | [Fibers](../lean/OrderedFlags/Fibers.lean) takes ranks through the current position and bounds multiplicities by first and last occurrence. [Spread](../lean/OrderedFlags/Spread.lean) proves equation (9), and [Distinct](../lean/OrderedFlags/Distinct.lean), `distinct_bound`, sums over ranks. [Line](../lean/OrderedFlags/Line.lean), `line_bound`, supplies the independent set for a surjective sequence. |
| Theorem 8 | [Chart](../lean/OrderedFlags/Chart.lean) normalizes points and rows on the kernel of a chart functional. [Projective](../lean/OrderedFlags/Projective.lean), `projective_bound`, sums over charts. Vectors and functionals are nonzero representatives. Distinctness excludes simultaneous proportionality by independent scalars. The theorem bounds the length of a consistent sequence, hence every independent set by restricting the order. |

The inversion in Corollary 2, analytic estimates, numerical comparisons, projective clique argument and projective line example are in prose. The Lean statements have no hypothesis asserting any of the cited Ramsey bounds.

## Computational checks

[Exact Python checks](../checks/flags.py) enumerate constraints and witness rows over the prime fields of order two and three. For $D=q=2$ they visit every reachable constraint state, including transitions that repeat flags. For $(D,q)=(3,2),(2,3)$ they test all extensions through length three. They check the variance, the incidence slices, the first failure bound, the multiplicative decrease and the sum over extensions. Distinct sequences are tested by full enumeration for $D=q=2$ and by seeded greedy samples in the other cases.

The projective checks enumerate charts for these parameters, verifying incidence in both directions, injectivity and chart coverage. Integer arithmetic verifies the example $R(9,2^{42})>2^{199}$ through $\log_2 A\le12t$ and $4n\,2^{12} B<tN$. The dyadic choice of field is tested around powers of two for $t/D$.

## Prior work

[Bradač, Theorems 1.1 and 1.3](https://arxiv.org/abs/2605.28793v3) treats fixed and growing clique size. Lemmas 2.9 and 2.12 use different flag sets. Claim 2.13 marks extensions of an incident sequence and monitors one cumulative rank class per unmarked step. Section 3 of the draft uses a product over thresholds. Existing formalizations include [the offdiagonal repository](https://github.com/wpegden/offdiagonal) and the fixed-clique [Palomar entry PALOMAR-2026-12-22-000119, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-12-22-000119-v1.json).

[Chen, Theorems 1.2 and 1.3](https://hexagonmath.org/pdf/2612.08221v1#page=3) gives [uniform asymptotic estimates](../../../literature--turan1941.2--chen-uniform.json). His Propositions 3.1 and 3.2 use incident flags over prime fields and nonincident pairs over fields of order a power of two. The lower estimates are jointly stronger than the explicit threshold in Theorem 1 for $d\ge4$ as $t/d\to\infty$. Theorem 5 permits a direct finite calculation without asymptotic constants. The SHA-256 digest of Chen’s PDF is `c9a279b7a9401ea88b91d4dd7baa40c79f9f94fbf5efc5b4e44e094d36b597b6`.

[Kandasamy, Zhou and Segal, Definition 2.1 and Theorem 2.9](https://arxiv.org/abs/2610.06969v2) treat projective flags in dimension four ordered by point. The paper’s explicit estimate includes a term $96(q+1)^2(q^2+q+1)$. The arbitrary-order estimate in Theorem 8 improves the numerical bound throughout this family. The line argument occurs in [§1 of the notes on large independent sets](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/flag-obstruction/). The [companion notes](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/proof/) bound the independence number for random streams with repetitions over prime fields.

The catalogue separates [published results](../../../literature--turan1941.2--survey.json) from the [four-clique preprints](../../../literature--turan1941.2--four-cliques.json), [September preprints for larger fixed cliques](../../../literature--turan1941.2--fixed-clique.json) and [fixed-clique upper estimate](../../../literature--turan1941.2--factorial.json).
