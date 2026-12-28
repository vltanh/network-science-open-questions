# Formal scope

The [manuscript](paper.pdf) interprets [Aldous, Example 5.9](https://doi.org/10.1007/BFb0068322) on the cube of side three, with three nonzero powers of each turn. The [challenge](../lean/palomar/CubeWalk/Challenge.lean) states finite estimates used in the proof. The [proof routes](paper_routes.tsv) give the dependencies among numbered results.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `axisTable` | The local transition counts for each nonzero syllable of either walk. |
| Lemma 2 | `descent` | Decreasing rank within endpoint fibers produces surviving representatives. |
| Theorem 3 | `imageTest` | A witness set carries the selected paths and has at most the proposed capacity. |
| Lemma 4 | `cutoffs` | The rational event margins exceed the distance threshold. |
| Lemma 5 | `step` | A projection controls the change of a correlation by energy times norm loss. |
| Theorem 6 | `trajectory` | An ordered product of face averages loses at most the stated rational function of the total energy. |
| Lemma 7 | `sphere` | Charge a representative of each endpoint to the nonnegative loss. |
| Theorem 8 | `profile` | Disjoint spheres and the squared norm identity give a rank bound. |
| Lemma 9 | `orbit` | Count multiplicities over the character twists in an ambient spectrum. |
| Lemma 10 | `rounding` | The scalar error budget for the rounded matrix products is at most one thousandth. |
| Lemma 11 | `rows` | Absolute row sums control the quadratic form of a real symmetric matrix. |
| Theorem 12 | `enclosure` | A Gram certificate and a rounding bound give the quadratic upper bound. |
| Lemma 13 | `powers` | Compare powers of nonnegative eigenvalues at the specified gap ratio. |
| Theorem 14 | `grid` | Cumulative tail bounds on a decreasing grid control a sum. |
| Theorem 15 | `thresholdTest` | The trace inequality implies distance below Aldous's threshold. |

## Interpretation

The type **Axis** represents both exponents modulo four. A Boolean parameter selects the ordinary face walk when true. The local count includes the identity output separately. The image argument uses natural ranks on a finite set of words. In the application the rank orders words by score, length and lexicographic order. The numerical cutoffs certify the rational comparisons for the displayed integers.

Inner products use real coordinates. For a projection $D$ the condition on **IsProjection** requires $f-Df$ to be orthogonal to the range for every $f$. The product estimate works for time-dependent projections. The profile estimate takes a list covering each sphere, an upper bound on its mean loss and a squared norm identity as hypotheses. It does not assume that words represent distinct group elements.

The orbit lemma counts known multiplicities, conditional on the product of orbit and stabilizer sizes. The rounding lemma bounds the scalar error budget. The matrix test takes a nonnegative quadratic form, a symmetric residual and a bound on the difference of quadratic forms. Its application uses real and imaginary coordinates. The grid theorem uses cumulative counts above strict cutoffs, allowing repeated eigenvalues.

## Manuscript and computational arguments

The reduction from stickers and centers to group walks, the recurrence for histories, the finite automaton, the trace representation and its application to canonical face lists are manuscript arguments. This includes the passage from the profile to a cutoff on representation dimensions, the classification and matrices of the blocks, the rounding and overflow analysis, the frame comparison and the final spectral estimates. The main theorem has no end-to-end Lean proof.

* [Word enumeration](../checks/events.py) checks both possible last letters whenever both occur, tests conservation of mass, verifies the local transitions, compares the automaton with literal enumeration on short words and computes event sizes.
* [Coordinate comparisons](../checks/coordinates.py) compare products of parallel face permutations to the layer-pair coordinates. The tests check every product of permutations on four symbols in the Young bases and each power of a face generator in a block with color and tableau factors. On both sorts of cubie the transfer of each sticker in a frame verifies the phases in a representation with a single distinguished position.
* [Small blocks](../checks/blocks.py) enumerates the partition labels and constructs approximations using integers. The [Gram calculation](../checks/gram.cpp) checks the proposed factors by integer arithmetic. The numerical factorization has no role in acceptance beyond producing candidates.
* [Spectral summation](../checks/profile.py) checks the rotation lengths and canonical counts, computes the rank cutoff and evaluates the grid with rational arithmetic. The face sphere sizes and group order come from [Rokicki, Kociemba, Davidson and Dethridge, Section 4 and Table 5.1](https://doi.org/10.1137/120867366).

## Context and open bounds

[Qu, Rokicki and Yang, Section 3](https://arxiv.org/abs/2410.20630v1) give sampling evidence on the outer face walk at level $1/4$. [Vaseghi, Section 4](https://doi.org/10.5281/zenodo.24760486) gives a gap bound of $1/600$ for that walk. The [generalized cube formalization](https://github.com/shubhamphal/mathoverflow-438553/blob/f8d8a36d1f423ddda5406a5228a290918b0d9806/paper/mathoverflow_438553.tex) concerns spectral gaps across cube sizes. [Hough, Section 1.1](https://arxiv.org/abs/2612.35427v1) considers signed quarter turns and side at least four. The matrix bases used here follow [Pan and Kondor's supplement](https://proceedings.mlr.press/v130/pan21a/pan21a-supp.pdf).

The precise mixing times are unknown. The dimension cutoff discards most information about the largest representations. One possible refinement is to estimate their low spectrum using projected sphere counts for the middle-layer walk itself. Priority for the quantitative bounds is open to review.
