# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/CubicPrecision) · [Challenge](../lean/palomar/CubicPrecision/Challenge.lean) · [Solution](../lean/palomar/CubicPrecision/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Model

The [definitions](../lean/CubicPrecision/Defs.lean) use rational values throughout. At order $j=4+2i$, `(rows i).1` is the row divided by $12$ for $j=4$ and by $j(j-1)(j-2)b_{j-2}$ otherwise. `advance` uses the previous row for the term of type 5 and the preceding row for the ratios in types 3 and 4. `Row.pair` specifies the selected term and total in common units. Normalization serves only to bound the exact probabilities.

An `Expr` is a positive linear calculation with truncation after each operation, including its literals. A scaling by a reciprocal represents a single division. `Draw` stores the expression for the preceding cumulative count, the next term and the list of subsequent terms. `Draw.total` extends the same addition order. `Draw.sample` counts binary words for the upper threshold minus those for the lower threshold and divides by the number of words. `Draw.admits` tests depth and exact membership in the row or unit-choice cases. `traceOK` includes the length bound. An arbitrary finite index set can distinguish histories with identical numerical expressions.

## Correspondence

The comparison uses `CubicPrecisionChallenge`. The [audit](../lean/scripts/Audit.lean) checks the library and Solution. The declarations below belong to `CubicPrecision`.

| Manuscript | Declaration | Argument |
| --- | --- | --- |
| Lemma 1 | `fraction` | Induct on the normalized row pair and bound every positive fraction |
| Lemma 2 | `chopping` | Use the leading binary exponent and the floor on its grid |
| Lemma 3 | `evaluation` | Propagate one-sided loss by depth |
| Lemma 4 | `threshold` | Count all binary words below a representable threshold |
| Lemma 5 | `emptyTerm` | Identify equal endpoints for a zero term |
| Lemma 6 | `localError` | Combine the final addition, the grid ceilings and the frequency bound |
| Theorem 7 | `eventError` | Multiply both lower factors along each history and sum |
| Theorem 8 | `sufficient` | Bound the precision with integer ceiling logarithms |

The exact count formulas, their normalization, the interpretation of products as probabilities of disjoint histories, the size and depth accounting, and the proof of uniform graph generation in exact arithmetic are manuscript arguments. Lean proves the numerical inequalities for the normalized recursion and for expressions and histories meeting the stated conditions. The event bound is independent of a tolerance. The ceiling formula in Lean takes rational tolerances. For real tolerances the manuscript uses the same comparison to the event bound.

## Verification

The Challenge contains the problem statements with proof placeholders. The library and Solution use only the standard Lean axioms. [Replay](../checks/replay.py) checks exports with Lean, Nanoda and verified Con-Ron. [The independent arithmetic checks](../checks/precision.py) use Python fractions, enumerate the small graphs directly from edge sets and sum the algorithmic probabilities separately for each graph. The table tests include orders through 256. These examples serve as regression tests. No graph generator or machine-level floating-point implementation is part of the formal claim.
