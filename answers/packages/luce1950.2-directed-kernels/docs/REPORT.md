# The source question and the Lean statements

[Luce, Section 2, pp. 172–175](https://doi.org/10.1007/BF02289199) specifies that the walk length is positive and that its endpoints may coincide. With $m$ vertices, $p$ arcs and diameter budget $n$, write $r=p-m$ and $s=m-n$. Equation (4) imposes $r=s$. Proper connectivity asks for $D^+\le n$. Exact connectivity asks for $D^+=n$.

## Scope of the classification

[Theorem 2](paper.pdf#page=4) uses the [published heart reduction](../../../literature--luce1950.2--heart.json) to represent every strong digraph of positive excess. Lemma 1 computes distances between branches and interior points, including returns at both types of vertex. Capping all lengths at $s+1$ preserves the acceptance decision for positive $s$ after recomputing the order. In particular, at Luce’s count both the number of branches and the largest length used in the test depend only on $m-n$. At $s=0$ the bound is automatic and the exact test uses lengths capped at two.

The [flower bound](../../../literature--luce1950.1.json) uses ordinary distances. The example in [Gol’dberg, Figure 1](https://www.mathnet.ru/eng/dan32591) has positive diameter five too, since each vertex is on a cycle of length at most four. The [Hirschberg and Wong](https://doi.org/10.1016/0095-8956(79)90042-X) construction for even $n<m-1$ uses cycles of length at most $n/2+1$. Their single directed cycle at ordinary diameter $m-1$ would require $m$ steps for a return.

## Lean definitions

[Defs](../lean/DirectedKernels/Defs.lean) uses branch and link types `V` and `E`. A `Heart` is a pair of endpoint maps. Parallel links are different elements of `E`. The legal assignments have positive lengths, forbid unit loops and allow at most one unit link per ordered pair. In the expansion, `Valid` selects all branches and the interior positions $1\le i<w_e$. An arc goes from position $i$ to $i+1$ on a link. Branches represent the positions at $0$ and $w_e$.

The proposition `Allows K w d N` requires a positive walk of length $t$ with $t+d\le N$ for every ordered pair of valid points. The proposition `Threshold K w r s` uses $d=r+s$ and $N=\sum_e w_e$. This avoids subtraction in the natural numbers when a capped expansion is too small. The tests use existential routes with a bound on their cost. This is equivalent to a bound on the minimum route cost. A branch return has an existential choice of first link.

The [formalization metadata](../lean/palomar/DirectedKernels/formalization.yaml) maps manuscript results to [Solution](../lean/palomar/DirectedKernels/Solution.lean). The targets share the namespace `DirectedKernelsChallenge`.

| Manuscript | Lean statements and arguments |
| --- | --- |
| Equation (1) | [Counts](../lean/DirectedKernels/Counts.lean) proves `parameters` by counting strict interior positions and `heart_size` by adding degrees. `cap_size` and `cap_legal` give the size and legality of templates. |
| Lemma 1 | [Walks](../lean/DirectedKernels/Walks.lean) proves `decompose` by induction on walks. [Metric](../lean/DirectedKernels/Metric.lean) proves `metric` in both directions, constructing walks for all valid positions. |
| Theorem 2 | [Routes](../lean/DirectedKernels/Routes.lean) proves `simplify` and `omitted`. A route without repeated branches avoids all links entering its start or leaving its end. [Truncation](../lean/DirectedKernels/Truncation.lean) proves `capped_sum`, `monotone` and `truncation` using the complementary set of links. |
| Theorem 2 and exact diameter | [Counts](../lean/DirectedKernels/Counts.lean) gives `classification` at order $n+s$. The statements `exact_classification` and `exact_ceiling` impose failure at $n-1$, separating positive $s$ from zero. |
| Proposition 4 and Theorem 8 | [Bound](../lean/DirectedKernels/Bound.lean) proves `long_bound` and `all_long`. The obstruction `failure` gives a set with $2\lvert C\rvert+b\ge2r$, $b\le2$, and $\sum_{e\in C} w_e+b<r+s$. The statement `ceiling` handles every positive weighting of a strong heart at $s=0$. |
| Theorem 6 and Lemma 10 | [Degrees](../lean/DirectedKernels/Degrees.lean) works directly with finite neighbor sets. `Three.Within` requires one, two or three steps even at equal endpoints. [Centers](../lean/DirectedKernels/Centers.lean) proves `three_neighbors` and [Rectangle](../lean/DirectedKernels/Rectangle.lean) proves `rectangle`. [Three](../lean/DirectedKernels/Three.lean) gives `lower` by the argument on p. 15, allowing loops. |

The Lean statements begin with a heart and its lengths, except for the direct neighbor-set proof at diameter three. Suppression and reconstruction up to isomorphism, the sharp examples, the characterization of equality, the minimum criteria and the enumeration arguments are in the [manuscript](paper.pdf).

## Computational checks

[Verification](../checks/verify.py) tests all legal capped assignments on reduced hearts of excess one and two at $s=r$, and stretches long links with a fixed random seed. Direct positive distances come from searches on the expanded graphs. At small orders an independent Boolean calculation enumerates adjacency rows with nondecreasing positive outdegrees. Relabelling can always impose this order. The calculation tests the generator, the diameter-three extremizers and the absence of smaller examples through order six.

[Series](../checks/series.py) computes Burnside sums with rational coefficients. It verifies the functions on p. 11 by clearing denominators through the degree bound on p. 16. It also compares the counts for the largest positive diameter with the cycle rotation formula, and tests the leading coefficients from the failure analysis.
