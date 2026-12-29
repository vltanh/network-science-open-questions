# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/LocalStop/Challenge.lean) · [Solution](../lean/palomar/LocalStop/Solution.lean) · [Proof dependencies](paper_routes.tsv)

Declarations in `LocalStop` have matching targets in `LocalStopChallenge`. The comparison covers the numbered statements.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `contract` | A uniform row bound contracts signed vectors of total mass zero. |
| Lemma 2 | `accept` | The rare coin stays between one quarter and three quarters and gives the required acceptance mass. |
| Lemma 3 | `renewal` | Constant rejection mass and the renewal recurrence give the accepted mass through any finite attempt count. |
| Theorem 4 | `channel` | The residual matrix is stochastic, the centered bias is bounded, and the signed recurrence corrects the observation channel. |
| Lemma 5 | `twoModes` | Entrywise minorization follows from bounds on the side mode and the remainder. |
| Lemma 6 | `path` | The hidden sign recurrence gives positive correlation with an explicit exponential lower bound. |
| Theorem 7 | `budget` | A finite weighted sum of path biases requires a large time fraction under the stated error and short-path mass bounds. |

The definition `rare` uses the stationary mass, proposal mass and branch probability in that order. The matrices act by row transition probabilities. In Theorem 4 `rest` is the residual stochastic matrix and `centered` the signed contribution at termination. The signed expectation recurrence is a hypothesis. Theorem 7 permits any finite index type, with distance `k` and weight `w`. The application takes successful ideal transcript mass by distance and the ratio of expected time to the distance threshold as `t`.

The shift argument at an exact stopping time, matrix and sampling implementation, observation channel construction, bit complexity, random lift expansion and spectrum, oracle coupling and truncation, and optimal stopping on an orbit quotient are manuscript arguments. The formal statements do not certify a full algorithm or an oracle lower bound by themselves.
