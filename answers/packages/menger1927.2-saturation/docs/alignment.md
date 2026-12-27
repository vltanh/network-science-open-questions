# Formal statements and scope

[Manuscript](paper.pdf) · [Definitions](../lean/Arms/Defs.lean) · [Challenge](../lean/palomar/Arms/Challenge.lean) · [Solution](../lean/palomar/Arms/Solution.lean)

## Interpretation

[Menger, p. 105](https://doi.org/10.4064/fm-10-1-96-115) leaves the meaning of saturation open. The manuscript proposes joint inclusion maximality in a fixed ambient space. [Kurventheorie](https://archive.org/details/owb_P6-CDQ-976), pp. 28 and 331, gives background on openness of neighborhoods and maximality. The regularly branched setting is taken from the preceding sentence on p. 105.

In `allowed o p U`, the proposition `o` selects open neighborhoods when true and arbitrary neighborhoods when false. The outer bounds are always arbitrary neighborhoods. `Few F n` means that $F$ is the union of $n$ preconnected sets. Empty pieces are permitted. `At o p n` means there are arbitrarily small witnesses with this upper bound on frontier components and some neighborhood in which every allowed smaller witness needs at least $n$ pieces. That lower bound in a specified neighborhood is `Floor`.

For a subset $A$ containing $p$, `rim A U` represents the frontier in $A$ of $A\cap U$. This formula is Lemma 1. The definition `Simple` tests order one in $A$ by ambient traces. Every relative neighborhood is a trace of the corresponding kind. For the lower bound, a nonempty relative frontier is required for all sufficiently small neighborhoods. For the upper bound, preconnected frontiers must occur at arbitrarily small scales. A `Family` indexed by `Fin n` requires each member to be simple and any intersection between distinct arms to be contained in the singleton $\{p\}$. In `Saturated`, the pointwise order on families is inclusion in each coordinate.

## Correspondence

Each name is in `Arms` with a comparison statement in `ArmsChallenge`. The [proof dependencies](paper_routes.tsv) use the manuscript labels.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `relative` | Compute the relative frontier of a trace as a subset of the ambient space. |
| Theorem 2 | `maximal` | A nonempty admissible family in a Hausdorff space is maximal exactly when it covers. |
| Theorem 3 | `extend` | Extend every admissible family of at least two arms in a metric space to a saturated family. |
| Corollary 4 | `fromFan` | Enlarge the prescribed ranges of a fan of at least two arcs. |
| Proposition 5 | `singleton` | At order one the entire space gives a saturated arm. |
| Lemma 6 | `bridge` | Join two points of an open component by a closed connected subset within the open set. |
| Lemma 7 | `enlarge` | Add a closed nontrivial connected set to a frontier by changing the trace on it. |
| Lemma 8 | `separation` | Different pieces of an optimal frontier lie in different chambers for arbitrary neighborhoods. |
| Theorem 9 | `chambers` | Count the chambers exactly and obtain simply branched subsets by adjoining the root. |
| Theorem 10 | `localSaturation` | For arbitrary neighborhoods in a locally connected separable metric space every positive finite order gives a saturated family. |
| Lemma 11 | `reserve` | Find a neighborhood retained on the root side when replacing cuts with prescribed interface traces. |
| Lemma 12 | `preserve` | Disjoint links to a reserved set across disjoint interfaces rule out every smaller separating cut. |
| Lemma 13 | `trim` | Thin a shrinking chain to a connected subset with singleton relative frontiers. |
| Corollary 14 | `fromChains` | Disjoint shrinking chains imply saturation in a locally connected metric space. |
| Lemma 15 | `access` | Extract a shrinking chain inside an open set from the finite cover property. |
| Corollary 16 | `fromTubes` | Disjoint open sets satisfying the finite cover condition yield a saturated family under either neighborhood convention. |

## Hypotheses and limits

- A fan uses continuous injections from the closed unit interval with common initial point and no other intersections. Theorem 3 and Corollary 4 assume $n\ge 2$. The whole space need not have order one just because it contains an arc.
- In Theorems 9 and 10, second countability is equivalent to separability for metric spaces. A chamber is a connected component in $O\setminus\{p\}$. The dense replacement in Lemma 7 may destroy openness.
- A `Split` consists of two closed sides intersecting exactly in the finite deletion set, with $p$ in the first side only. `Reserved` quantifies over all such small cuts missing an interface. The interfaces in Lemma 12 are the actual intersections of closed covers. Lemma 12 requires reservation and links to the same target.
- A `Chain` consists of connected open links with consecutive intersections, nonconsecutive closures disjoint, every closure missing $p$, and eventual containment in every neighborhood of $p$. An `Endpoint` requires a connected set containing $p$ and arbitrarily small open witnesses with singleton relative frontier. In `Approach`, the finite covers must lie inside the open tube and inside the prescribed neighborhood.

Theorem 10 proves the arbitrary-neighborhood conclusion for locally connected separable metric spaces. Corollary 16 proves a sufficient condition for the open and arbitrary conventions. **Section 6 is a manuscript argument.** Lean does not derive the open tubes from the order bound. The application of [Tymchatyn’s Theorem 1](https://doi.org/10.2140/pjm.1976.66.291), the quotient iteration, the lifting of the blocks and the verification of the finite cover property for the unions lie outside the formal proof. The application of the [component and extension results](../../menger1927.1-branching/docs/paper.pdf) under (F), the discussion of other meanings of maximality and the illustrative examples are manuscript material. No conclusion is claimed for a general metric space with only the order hypothesis at one point and no local connectedness or (F).

The Lean arguments use Mathlib on [connected components](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Connected/Basic.lean), [local connectedness](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Connected/LocallyConnected.lean) and [the cardinality of real intervals](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Real/Cardinality.lean).
