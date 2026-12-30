# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/TripleBits/Challenge.lean) · [Solution](../lean/palomar/TripleBits/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `TripleBits` and the comparison namespace is `TripleBitsChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `incidence` | Summing the lifted edge predicate over endpoints gives the hit count, at most the area of the block. |
| Lemma 2 | `ratio` | The edge incidence and triangle inequalities imply the bound on the induced triple ratio. |
| Lemma 3 | `normalize` | Normalization and the threshold at side length one give absolute query error at most the side length divided by 64. |
| Lemma 4 | `linearMoments` | A linear form in uniform signs has the stated second and fourth moment estimates. |
| Theorem 5 | `moments` | The bilinear query has second moment equal to the squared coefficient norm and fourth moment at most nine times its square. |
| Lemma 6 | `identity` | Hit differences equal the signed query and the squared coefficient norm counts disagreements. |
| Lemma 7 | `smallBall` | A fourth moment estimate bounds the mean of a majorant for the large deviation event from below. |
| Theorem 8 | `block` | The error rates of a common decoder bound the distance between two blocks. |
| Theorem 9 | `representative` | Each message has a representative table with small expected distance under the encoding. |
| Lemma 10 | `weight` | The mean weight about any center decays exponentially in the number of bits. |
| Theorem 11 | `states` | Average loss at most one percent implies the stated lower bound on the cardinality of the message set. |

For finite index types `B` and `I`, `Table B I` represents the blocks indexed by `B`, each a Boolean matrix on `I`. In the application the type `B` has size $g^2$ and `I` has size $w$. The numerical ratio cap $B$ in the manuscript is separate from this index type. `Query I` holds the two vectors of Boolean labels. `send` and `read` are arbitrary deterministic functions. The hypothesis `good` bounds average error over all tables, blocks and signs. The distance guarantee in Theorem 9 averages over all tables, including the message they induce.

The manuscript proves the passage from simple graph streams to these finite statements. In particular, it establishes the counts for complete streams, padding, the common split, the sizes realizing a given promise, the fixing of randomness and the conversion from messages to bits. It gives the sampling upper bounds. The finite checks illustrate these arguments on small instances.
