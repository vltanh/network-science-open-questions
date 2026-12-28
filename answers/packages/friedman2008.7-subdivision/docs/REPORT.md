# Formal scope

The [manuscript](paper.pdf) states the realization and optimality results. The [Challenge](../lean/palomar/HalfLoop/Challenge.lean) specifies the Lean statements, and the [proof routes](paper_routes.tsv) give the dependencies between numbered results.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `liftTurn` | Characterize turns between lifted darts. |
| Lemma 2 | `liftRow` | Sum the possible successors over both sheets. |
| Theorem 3 | `lifting` | Preserve positive supervector bounds under a double cover. |
| Lemma 4 | `innerTurn` | Identify the unique next segment inside a chain. |
| Lemma 5 | `endTurn` | Identify the legal turns at a chain endpoint. |
| Lemma 6 | `innerRow` | Compute a row sum at an interior vertex. |
| Lemma 7 | `endRow` | Compute a row sum at an endpoint. |
| Theorem 8 | `subdivision` | Extend and restrict positive supervectors on the ordinary subdivision. |
| Lemma 9 | `unlock` | Remove all long reversal-fixed darts by switching sheets. |
| Theorem 10 | `realization` | Realize every finite dart system by unit lengths at equal rate infimum. |
| Lemma 11 | `anchored` | Bound the total count using concatenation of equal increments. |
| Lemma 12 | `cubicNorm` | Evaluate the squared norm under the cubic turn matrix. |
| Lemma 13 | `rootTest` | Exclude singularity against a strict diagonal contraction. |
| Lemma 14 | `lowMul` | Compare the low coefficients after multiplication. |
| Theorem 15 | `rigidity` | Identify the competing polynomial given divisibility, degree and sign bounds. |
| Lemma 16 | `powers` | Bound the integer branching product by comparison of powers. |
| Lemma 17 | `sizes` | Check the size bounds in the extremal example. |
| Lemma 18 | `passage` | Determine the return block value at the common critical point. |
| Theorem 19 | `forced` | Recover the stem length, the arm lengths and the edge cost from their exponents. |

## Interpretation

The graph data consist of a dart set, origin, involution and positive integral lengths invariant under reversal. A turn is allowed when the next dart starts at the endpoint of the previous dart and differs from its reverse. Switching sheets on an edge means changing the sheet at the endpoint, identically for the two directions. Every fixed dart longer than one must switch. Fixed darts of length one may be left on their own sheet.

The finite theorem uses all positive $r$ for which the turn sum of a positive vector at each dart $e$ is at most $r^{l_e}$ times the entry there. The infimum defines the rate. The vertex type allows arbitrary sets of segment codes as names for interior vertices. Only the image of the origin map is used by edges, so unused names are isolates that can be omitted.

The identification with irreducible walk growth is a manuscript argument. The anchored estimate assumes the concatenation bound for pairs of returns. The infinite extension uses that bound and rotation of the prescribed initial offset. In the lower bound the polynomial theorem assumes divisibility, signs, degrees and a gap in the initial coefficients. The final cost identity assumes a permutation of lengths. The minimal polynomial, entropy and classification arguments establishing those hypotheses for the graph are manuscript proofs. The size theorem has no end-to-end formal proof.

## Checks and attribution

The [checks](../checks/verify.py) compare length-specific dart counts with explicitly constructed lifts. They cover whole loops, parallel edges, unit half-loops left unswitched, disconnected inputs, forced positions, and a closed walk which changes sheet. The reduced shape search tests candidate return equations by exact integral polynomial division.

[Friedman](https://arxiv.org/abs/cs/0405020) proves subdivision invariance for ordinary edges. [Kratochvíl and Nedela](https://arxiv.org/abs/2504.17387) describe the double cover switching at the semi-edges. [Alon, Hoory and Linial](https://doi.org/10.1007/s003730200002) give the nonreturning walk estimate. Priority for the application and the sharp size bound remains open to review.
