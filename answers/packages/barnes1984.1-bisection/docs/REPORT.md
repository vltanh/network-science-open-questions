# Formal scope

The [manuscript](paper.pdf) treats the Leighton comparison for connected simple graphs of even order. The [challenge](../lean/palomar/BisectionBounds/Challenge.lean) fixes the following statements in terms of finite arrays and energies. The [proof dependencies](paper_routes.tsv) match the library audit.

| Draft | Lean result | Content |
| --- | --- | --- |
| Lemma 1 | `splitRows` | Scaled row totals admit an equal split respecting both prefix caps. |
| Lemma 2 | `rectangle` | For any row prefix there is a vertex half certifying its first rectangular cap. |
| Lemma 3 | `support` | A balanced sign dominates a centered planar projection. |
| Theorem 4 | `circleTest` | The full row LP is bounded above by a centered circle test. |
| Corollary 5 | `completeCap` | Complete graph energy bounds the row program. |
| Theorem 6 | `congestion` | Short signed flows give a variational lower bound. |
| Theorem 7 | `pathCap` | A regular polygon bounds the path program. |
| Theorem 8 | `bridgeFloor` | A two-valued diagonal certifies the large lower bound for the bridge graph. |

## Interpretation

The vertices are integers starting at zero. `Frame` supplies a traceless shift, unit vectors, Parseval and spectral expansion for all real inputs. The frame may present eigenvectors in any order. `Rows` uses an existential balanced sign in each row, which is equivalent to the row maximum over the finite set of sign patterns. `Split` asks for a common witness for both caps in that row. The proof orients a sign to attain this.

`BelowRows` states that every cost level attainable or improved in every frame is an upper bound for four times the proposed value. `AbovePair` uses each trace-zero diagonal and every lower bound on its energy over orthonormal pairs. These avoid assumptions about diagonal attainment. The manuscript derives their meaning for the chapter's bounds using finite-dimensional spectral decomposition and minimization. Lean proves the tests under the indicated definitions. It does not construct a spectral basis of a given matrix or connect a separate linear programming library.

`Routed` gives unit signed flows as identities on arbitrary test vectors, a length bound on the absolute flow, and an aggregate load bound counting both directions. Simple paths or convex mixtures supply these hypotheses in the manuscript. The congestion proof allows cancellation within each signed flow. The complete graph test requires energy domination by the sum over all pairs, and zero energy on constants zero and one. The path and bridge results use their explicit energies.

## Limits and checks

The graph translations, optimal loads of the example routings and asymptotic deductions are outside the comparison targets. The higher-dimensional semidefinite test, zero-shift refinement on the bridge, estimate for ceilings via clipping and the extension to other sizes are manuscript proofs. The question concerns bisection lower bounds. The comparison is specific to all-pairs congestion and does not determine layout area.

The [finite checks](../checks/bisection.py) enumerate graphs through order five, sample larger labelled graphs with a fixed seed and omit disconnected instances. They enumerate balanced signs on the even instances and use symmetric Jacobi rotations with residual checks to test the caps and costs under different shifts. Floating-point checks have absolute tolerance at most $10^{-8}$. The script tests path and bridge energies, counts loads by traversing the constructed routes, and checks the two median orientations using exact cut arithmetic, including odd orders and ties. The numerical tests supply evidence independent of the proofs.

[Preis, Section 3.3.3](https://digital.ub.uni-paderborn.de/hsmig/download/pdf/2296#page=53) exhibits opposite preferences for the classical spectral and routing bounds. [Sensen](https://digital.ub.uni-paderborn.de/hsmig/download/pdf/3057) compares spectral and multicommodity lower bounds. [Schuster and Liśkiewicz](https://doi.org/10.4230/LIPIcs.ESA.2017.66) identify Boppana's optimum with the balanced semidefinite optimum. The draft concerns the entire interval of optimized Barnes and Hoffman programs. A remaining question is when the full optimized row bound attains its semidefinite upper bound.
