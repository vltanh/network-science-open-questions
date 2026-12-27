# Circuits and the formal statements

[Challenge](../lean/palomar/HakimiCircuits/Challenge.lean) defines the model and poses the statements. [Solution](../lean/palomar/HakimiCircuits/Solution.lean) imports the proof library. The [comparator](../lean/palomar/HakimiCircuits/comparator.json) compares their declarations. The [audit](../lean/scripts/Audit.lean) checks axiom dependencies in the solution and library, including private helpers. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

## Counting model

A finite set of natural labels selects rows and columns of a symmetric natural matrix with zero diagonal. The entry at distinct labels is the number of edges available on that pair. In [Matrix](../lean/HakimiCircuits/Matrix.lean), **paths** counts choices of the first edge and deletes the start, so vertices cannot recur. The value at equal endpoints is one, representing the trivial path. The number of available labels bounds the recursion.

In [Circuits](../lean/HakimiCircuits/Circuits.lean), **circuits** counts each circuit at its greatest label. A pair of parallel edges gives a digon. A longer circuit through that label comes from a simple path between distinct neighbors after deletion. Taking the smaller neighbor first fixes the orientation. Thus the count uses edge sets, including distinct choices in every traversed parallel class.

## Optimization

**ListData** reserves a largest label $h$ for a hub of maximum degree $D$. On the other labels the prescribed degrees sum to $D+2s$. A **Labels** assignment is a bijection from graph positions to degree-list slots away from the hub. Hence **Realizes** describes exactly the degree realizations, allowing equivalent indexings. The flag **up** selects maximization when true and minimization when false.

| Manuscript | Formal content |
| --- | --- |
| [Equation (1)](paper.pdf#page=4) | [Hub](../lean/HakimiCircuits/Hub.lean) gives **score_iff** for all attainable counts before pool restrictions. [Affine](../lean/HakimiCircuits/Affine.lean) proves **hub_identity** with the subtracted term moved to the left and **score_affine** for a change of one active demand. |
| [Theorem 5](paper.pdf#page=5) | [Offer](../lean/HakimiCircuits/Offer.lean) requires enough substitutes on either side of every excluded position, with the lower substitutes still supporting the active degree. [Small](../lean/HakimiCircuits/Small.lean) proves **offers_small**. [Optimize](../lean/HakimiCircuits/Optimize.lean) proves **improve_one** and iterates the exchange. |
| [Theorems 1 and 5](paper.pdf#page=2) | [Extrema](../lean/HakimiCircuits/Extrema.lean) gives **threshold_iff**, **optimal_iff** and **pool_tie** for both signs. [Attain](../lean/HakimiCircuits/Attain.lean) constructs a realization and proves attainment. [Main](../lean/HakimiCircuits/Main.lean) gives **restricted_extrema** for a common pool supplying both optimizers. |

## Path and circuit bounds

| Manuscript | Formal content |
| --- | --- |
| [Theorem 11](paper.pdf#page=21) | [Rounding](../lean/HakimiCircuits/Rounding.lean) gives **marked_bound** by induction on products. [Bypass](../lean/HakimiCircuits/Bypass.lean) proves the path identities at a degree-two neighbor. [Product](../lean/HakimiCircuits/Product.lean) proves **rounded_paths**, the squared estimate in natural arithmetic. |
| [Lemma 16](paper.pdf#page=36) | [Peak](../lean/HakimiCircuits/Peak.lean) proves **peak_list** and **peak_partition**. [Reverse](../lean/HakimiCircuits/Reverse.lean) reverses paths. [PathGap](../lean/HakimiCircuits/PathGap.lean) proves **paths_peak**, **paths_two** and **path_band**. The predicate **Chain** strips one bundle at a time and ends at a graph of mass zero. |
| [Edge budget](paper.pdf#page=37) | [Absolute](../lean/HakimiCircuits/Absolute.lean) proves **circuit_peak**, the inequality $C+2\le2J(m)$. [Line](../lean/HakimiCircuits/Line.lean) proves **degree_cap** at a greatest label and **large_pair** between neighbors of that label. |
| [Theorem 18](paper.pdf#page=52) | **run_band** handles the final inference on an actual remaining graph assuming the numerical threshold after substitution of the contribution of the run of triple bundles. |

## Scope and finite calculations

The [smaller pools](paper.pdf#page=53) use a decreasing sum of assigned indices in the manuscript. The common pool in **restricted_extrema** has bound $2s(s+2)$ and permits a direct exchange into the pool. The running times, the structure and algorithms for the minimum, the trace and compression arguments at the maximum, the rooted inequality, the branch calculation and the full fixed-size and stability classifications are manuscript results. The algorithms for bounded degrees and for small excess appear in the manuscript. The [Python solver](../checks/circuits.py) implements the hub algorithm and selected additional rules.

The [branch test](../checks/budget.py) implements the proof on [pages 43–47](paper.pdf#page=43). Each row bounds weighted path counts at prescribed neighbor adjacencies. The test compares sums of integers and verifies the recurrence inequalities needed to pass to every larger budget. The proof on the surviving local configurations is on page 47.

[Verification](../checks/verify.py) independently counts circuits by connected edge subsets of degree two and by products on simple support cycles. It compares the degree extrema and witnesses, checks the rooted and rounded inequalities and their gap or equality conditions, tests the arithmetic constants and enumerates typed trees for the assembly criterion.
