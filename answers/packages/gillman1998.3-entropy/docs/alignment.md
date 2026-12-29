# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/LabelEntropy/Challenge.lean) · [Solution](../lean/palomar/LabelEntropy/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The formal statements use real-valued scores. In the circular construction, `s j i` is the centered surprisal of a clipped word of length at most `width L j`. Its norm is the standard deviation. The permutation translates by the half-window length. The sum `discrepancy` collects centered information densities across the midpoints.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `interfaceMoment` | Bound the exponential moment of the log ratio from a conditional envelope and the column marginals. |
| Lemma 2 | `secondMoment` | Pass from an exponential moment to a second moment. |
| Lemma 3 | `moving` | Sum a triangular covariance expression under signed partial sum bounds. |
| Lemma 4 | `scaleBound` | Bound one clipped scale by a geometric majorant. |
| Theorem 5 | `dyadic` | Deduce the norm bound in a real normed space from the initial, terminal and discrepancy estimates. |
| Lemma 6 | `codeRegret` | Bound absolute log error by the mean log ratio plus a constant. |
| Lemma 7 | `majority` | Amplify subset bounds on joint failure probabilities by a majority rule. |

The first lemma permits zero table cells and avoids division by zero by retaining only positive marginals. In the last lemma the finite underlying measure need only satisfy the subset inequalities.

The comparison does not formalize the hidden Markov process. The entropy sandwich, conditional envelope, signed operator estimates, circular application verifying the hypotheses of Theorem 5, skipped-batch contraction, coding bounds, bit complexity and impossibility argument are manuscript proofs. The [estimator tests](../checks/entropy.py) are computational checks.
