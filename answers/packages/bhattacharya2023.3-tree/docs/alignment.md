# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/BridgeRows/Challenge.lean) · [Solution](../lean/palomar/BridgeRows/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The declarations belong to `BridgeRowsChallenge`. In Section 3 the family has a finite index type. The columns have a measure, the sample has a probability law, and the letter type is finite in the cardinality bounds. The predicate `Rows` includes distinctness modulo null sets, binary values, an edge coefficient bounded below, a constant pair sum and a variation bound on the other term. The predicate `Encoding` gives a vector for each sample and row, equal for equal letters at that sample, with the prescribed mean and a bound on its centered norm.

| Manuscript | Declaration | Scope |
| :--- | :--- | :--- |
| Lemma 1 | `gapPoint` | Pointwise linear and squared gaps at a disagreement |
| Lemma 2 | `separated` | Separation of distinct rows by the squared L2 norm |
| Lemma 3 | `descent` | Selection of a common sample by centering |
| Lemma 4 | `update` | Energy growth for a bounded displacement |
| Theorem 5 | `compress` | Words of a fixed length with an aggregate approximation bound |
| Lemma 6 | `survivors` | Size of the set below the error threshold |
| Lemma 7 | `collision` | Separation precludes a shared accurate approximation |
| Theorem 8 | `packing` | Cardinality bound for separated Hilbert vectors with a sample representation |
| Theorem 9 | `rowBound` | Explicit row bound under the row and representation hypotheses |
| Lemma 10 | `diagonal` | Almost everywhere diagonal bound in a separable real Hilbert space |
| Lemma 11 | `equality` | Equality forces equal feature vectors almost everywhere |
| Lemma 12 | `doubleStar` | Evaluation of the double star polynomial |

The graphon application of Theorem 9 takes a finite list of representatives, the row space $L^2[0,1]$ and the common sample of the remaining positions. The manuscript establishes the hypotheses, including the lower bound from a bridge, and passes from arbitrary lists to a measurable partition. Lemmas 10 and 11 use iterated almost-everywhere hypotheses. The manuscript identifies the Gram features and proves the rooted clique and duplication arguments.

The fluctuation criterion, the graphon and coloring arguments, the decision procedure and the spectral characterization for trees are manuscript arguments. The [finite tests](../checks/profiles.py) check examples by exact arithmetic. Expert review remains open.
