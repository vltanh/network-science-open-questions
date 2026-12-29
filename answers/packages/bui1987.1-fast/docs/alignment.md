# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/TerminalFlow/Challenge.lean) · [Solution](../lean/palomar/TerminalFlow/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `TerminalFlow` and the comparison namespace is `TerminalFlowChallenge`. Boundary edges can have arbitrary distinct indices. Each is oriented out of the vertex set being analyzed. The integer `residual` sums one minus the signed flow over that boundary, and `openArcs` selects the edges with positive residual capacity. The predicate `decisions` expresses the minimum number of votes to accept an edge.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `cubic` | A density and separated-mark bound give a cubic margin. |
| Lemma 2 | `higher` | The mark and density bounds imply the higher-degree margin. |
| Lemma 3 | `localSaving` | Split gains with bounded connecting losses retain a positive fraction. |
| Lemma 4 | `geometric` | A geometric decrease bounds the cumulative boundary scans. |
| Lemma 5 | `uniformCore` | The cost comparison makes a minority correction profitable. |
| Lemma 6 | `residualSum` | Boundary size minus signed flow equals residual capacity. |
| Lemma 7 | `residualCount` | Residual capacity is at most twice the count of available arcs. |
| Theorem 8 | `growth` | A bound on net flow supplies the residual arc count. |
| Lemma 9 | `phases` | Strictly increasing integer lengths fit inside their range. |
| Lemma 10 | `detour` | Three long segments lose to the shorter route bound. |
| Lemma 11 | `segment` | An individual segment remains short in an admissible pair. |
| Theorem 12 | `vote` | With sufficiently few exceptions, the quarter threshold is exact. |

Theorem 8 takes the net flow bound as a hypothesis. Theorem 12 assumes the local voting rule off the exceptional indices. The graph arguments establishing those hypotheses, the random pairing estimates, the local and flow algorithms, and the probability and expected time conclusions are outside the Lean claims.
