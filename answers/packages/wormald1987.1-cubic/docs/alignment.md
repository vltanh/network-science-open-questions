# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/CubicOrbits/Challenge.lean) · [Solution](../lean/palomar/CubicOrbits/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `CubicOrbits` and the comparison namespace is `CubicOrbitsChallenge`. Fixed pairs are counted over the points of an orbit, each contributing the order of its stabilizer. In the transfer, `placement` is the integer $L$ of Section 4, `Weight` is the local sum $T$ and `chain` is the path product of Section 5. Division over the rationals in Lean is totalized. The probability interpretation uses positive denominators.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `mass` | The stabilizer orders in each orbit sum to the group order. |
| Theorem 2 | `orbitLaw` | Equal mass per orbit under uniform fixed-pair weights. |
| Lemma 3 | `ratios` | Length ratios possible under the cubic degree constraints. |
| Lemma 4 | `oneTarget` | Demands of cost at least two need distinct recipients of capacity three. |
| Lemma 5 | `positions` | Placement by successive binomial choices. |
| Lemma 6 | `merge` | The pending factorials give the binomial for merged demands. |
| Lemma 7 | `twoPerColumn` | Extreme exponents in a length interval of ratio three differ by at most one. |
| Lemma 8 | `branch` | Local product weights normalize to unit mass. |
| Lemma 9 | `refined` | Uniform refinement cancels positive local multiplicities. |
| Lemma 10 | `telescope` | Suffix ratios telescope on a path. |
| Theorem 11 | `pathLaw` | Summing auxiliary namings leaves the representative weight under the product formula. |

The finite group results use Mathlib's orbit-stabilizer theorem. The path identity assumes the factors describing the choices. The graph-level justification of those factors, orbit description, sufficiency of the degree table, complexity and computation remain manuscript or implementation arguments. The numerical counts and the Python source have no Lean certificate.
