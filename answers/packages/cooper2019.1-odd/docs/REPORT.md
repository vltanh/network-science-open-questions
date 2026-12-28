# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/OddFlips) · [Challenge](../lean/palomar/OddFlips/Challenge.lean) · [Solution](../lean/palomar/OddFlips/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Inputs to the graph argument

The [record lemmas](../lean/OddFlips/Records.lean) treat finite lists and permutations. In the graph application, cut indicators take the values zero and one. The path is filtered by the cycle marks of the joined graph before reading the segment heads, starting with record zero. For the link bound the component list is cut at an unchanged component and closed by repeating it.

The [reserve and path lemmas](../lean/OddFlips/Main.lean) take the degree sum bounds as hypotheses. Conflicts in the matching argument amount to sharing a vertex. The word reversal records endpoint permissions. Whether each swap is a legal flip is proved in the manuscript. The detour lemma uses two equal-size neighbor sets and a bound on the forbidden difference.

The [counting lemmas](../lean/OddFlips/Count.lean) use Boolean matrices agreeing off a bounded square. The comparison uses counting measure, one directed pair per transition and a fixed route table, including any diagonal padding. The hypotheses require the unrestricted Poincaré inequality, the telescoping identities and the multiplicity bound for nontrivial moves.

## Correspondence

The [audit](../lean/scripts/Audit.lean) checks the library and Solution. Comparator declarations are in the OddFlipsChallenge namespace.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `cancel` | Cancel a possible mismatch in an oriented permutation of side indicators. |
| Lemma 2 | `recover` | Recover increasing segment heads by a strict record scan. |
| Lemma 3 | `splice` | Bound ordered links lost across a common subsequence. |
| Lemma 4 | `dense` | Count available non-tree edges in a large-degree component. |
| Lemma 5 | `sparse` | Count available non-tree edges in a largest component for bounded degree. |
| Lemma 6 | `reserve` | Select objects avoiding a symmetric reflexive conflict relation. |
| Lemma 7 | `reversePath` | Reverse a word under permissions for new first and last letters. |
| Lemma 8 | `detour` | Find an exclusive neighbor avoiding forbidden vertices. |
| Lemma 9 | `codes` | Encode Boolean matrices and tags using a bounded support list. |
| Lemma 10 | `route` | Control the squared cost of a padded route table by its multiplicities. |
| Theorem 11 | `transfer` | Transfer a counting Poincaré inequality through a retraction. |

## Verification boundary

The selections and cut arguments on actual graphs, legality and support of the simulations, route construction, spectral normalization and asymptotic mixing theorem are manuscript proofs. The theorem in Lean transfers the finite inequality given its inputs. It does not instantiate them on the space of regular graphs.

The [graph checks](../checks/odd.py) enumerate regular graphs for $4\le n\le7$ and $d\ge2$ and examine their switches. They sample cubic cases on eight vertices, construct a cubic graph where a maximum label is on no cycle, force detours through triangles and squares and test both temporary connection procedures. The large-degree example joins cliques of order 102 in different cyclic orders.
