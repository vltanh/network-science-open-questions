# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ThetaSum/Challenge.lean) · [Solution](../lean/palomar/ThetaSum/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `ThetaSum`. The comparison namespace is `ThetaSumChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `greedy` | A common positive price supports an allocation at every total. |
| Lemma 2 | `atPrice` | Support implies maximal projection at the given total. |
| Lemma 3 | `squareGrid` | Every nonnegative real is within one half of a square root of an integer. |
| Theorem 4 | `allocation` | When four times the target total is at least the length, an allocation achieves the squared lower bound. |
| Lemma 5 | `combine` | Two quadratic envelopes combine with loss at most one quarter. |
| Theorem 6 | `envelope` | The aggregate envelope bounds normalized squared scores for any supported allocation. |
| Lemma 7 | `gram` | The Gram matrix of the enlarged vector family has identity diagonal blocks and the given off-diagonal entries. |
| Theorem 8 | `transfer` | There is a family of orthogonal copies of the prescribed size attaining the squared length bound and preserving orthogonality. |

The price predicate `Supports` ranges over all natural copy counts. The predicate `Fits` expresses a bound by every quadratic in the minimum defining $H$. In the mixed case of Lemma 5 the proof decreases the candidate integer when it is too large. Lemma 7 and Theorem 8 use coordinates indexed by a finite type. The copy index is a dependent pair of the old index and a valid local copy index. Empty blocks contribute no terms.

The endpoint minimization and sharpness examples in Theorem A, the reduction to extremal graph problems and the asymptotic arguments are outside the formal statements. The cited graph and geometric results enter only those manuscript discussions.
