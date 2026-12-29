# Conditional exchange and inference

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ActorMerge/Challenge.lean) · [Solution](../lean/palomar/ActorMerge/Solution.lean) · [Proof dependencies](paper_routes.tsv)

Statements use namespace `ActorMergeChallenge` and the library uses `ActorMerge`. Finite spaces carry real weights. An alphabet common to the channels can be obtained by adjoining unused states of mass zero. The product and exchange identities apply algebraically without nonnegativity where it is unnecessary. `Bool` encodes the two orientations. An upper-tail test rejects at a strict inequality, with ties included in the tail.

| Result | Declaration | Interpretation |
| :--- | :--- | :--- |
| Theorem 1 | `swaps` | Simultaneous invariance of a product of normalized factors is equivalent to local invariance and to invariance under any subset. |
| Lemma 2 | `pairing` | Exchange of matched states preserves a product exactly for equal normalized factors. |
| Lemma 3 | `tilt` | The exchange identity for a common exponential tilt holds even at zeros. |
| Theorem 4 | `support` | Equal laws under the tilt correspond to constant scores on the support. |
| Lemma 5 | `reversal` | A symmetric base gives reversal odds from the difference of scores. |
| Lemma 6 | `diagonal` | Reversal of the shared binary dyad uses the sender and receiver contrasts. |
| Lemma 7 | `signLaw` | A positive sum of orientation weights in each channel permits separate normalization. |
| Theorem 8 | `commonOdds` | Common positive odds give the mass of a pattern in terms of its number of positive signs. |
| Lemma 9 | `rank` | The rejected weight on one set is at most the cutoff times the set weight. |
| Theorem 10 | `conditional` | The within-cell tail test controls total rejected weight. |
| Theorem 11 | `simultaneous` | The union bound allows different scores and conditioning maps on one sample space. |
| Lemma 12 | `monotone` | Cross multiplication compares upper tails under power weights. |
| Lemma 13 | `grid` | Accepted projections satisfy strict bounds from rejected thresholds. |
| Lemma 14 | `recession` | A ray preserves strict coordinate lower bounds exactly for nonnegative slopes. |

For Theorem 11, finite tags for different pairs can be embedded into a common type. For Lemma 12 the denominators are positive on a nonempty space. Lemma 13 is in the real projection variable, after taking odds to be powers of a fixed base. For Lemma 14 the coordinates are the evaluations of the observed signed differences on the contrast vector.

The manuscript supplies the specialization from graphs to products, pooling and support interpretations, the reduction to sign counts, the binomial enumeration, the application of the general coverage bound to the grid region, the boundedness argument by compactness and separation, and the partition and tolerance decisions. These applications and the Python implementation are outside the comparator.
