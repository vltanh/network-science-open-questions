# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/CutCredit/Challenge.lean) · [Solution](../lean/palomar/CutCredit/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library uses namespace `CutCredit` and the comparator targets use `CutCreditChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | `project` | Elimination in the printed and ordered rows for arbitrary finite families with nonnegative side sums and slacks. |
| Theorem 2 | `dominance` | The ordered rows imply the original budget and the printed rows. |
| Lemma 3 | `pathBound` | The basic LP lower bound for parallel paths from the arc rows and budget. |
| Theorem 4 | `diamond` | Explicit binary arc values and a cut indicator witness with expenditure four and budget three. |
| Theorem 5 | `ceiling` | Total negative part over distinct cuts with at least three internal vertices. |
| Theorem 6 | `midpoint` | Half potentials give nonpositive differences attaining the bound. |
| Theorem 7 | `collapse` | Zero objective with all cut rows imposed and unit slack per cut. |
| Theorem 8 | `triangle` | Direct arc and single path inequalities, lower bounds and attaining arc data. |
| Theorem 9 | `budget` | A common lower bound on affordable residuals on threshold cuts is at most $R+1$ times the basic LP objective. |

The variable `ord` selects the printed rows when false and the ordered rows when true. The scalar `L` is an upper bound on the difference of the indicators. Setting it equal to the minimum of one and the prescribed arc entries encodes all their inequalities. The witnesses in Theorems 4 and 7 use zero, sufficient for every knapsack tie. The definition `rows` uses real indicators in the unit interval. The explicit indicator witness in the proof of Theorem 4 takes only binary values. Theorems 5 and 6 use complementary subsets of the internal vertices.

In Theorem 8 the projected constraints on the surviving arcs use the printed differences. In Theorem 9 the arrays `x` and `y` are the tail and head potentials. The threshold averaging proof uses finite endpoint weights. The hypotheses permit any common lower bound on the affordable residuals, in particular the integer optimum.

Interpreting these systems as graph models, identifying the knapsack optima, preserving the integer value by the ordered rows, lifting the direct-arc examples, and the single-arc sharpness example are manuscript arguments. The comparison makes no assertion about preprocessing that fixes individual interdiction variables.
