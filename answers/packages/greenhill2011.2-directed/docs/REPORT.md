# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/DirectedFlips) · [Challenge](../lean/palomar/DirectedFlips/Challenge.lean) · [Solution](../lean/palomar/DirectedFlips/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Graph conventions

The [definitions](../lean/DirectedFlips/Defs.lean) model weak connectivity by binary colorings constant on every arc. In a finite balanced digraph this agrees with strong connectivity, as proved in the manuscript. The successor exchange in [Rules](../lean/DirectedFlips/Rules.lean) is a statement about arbitrary self-maps. For a directed Hamilton cycle each vertex can reach each other before the switch, so the blocked hit afterward forbids a connected output.

The [record and edit lemmas](../lean/DirectedFlips/Records.lean) apply to the path through ordered components and to the ordered ring links. In [Main](../lean/DirectedFlips/Main.lean) the row and column hypotheses encode regularity. Saturation uses the absence of a spare at every common successor. The [comparison](../lean/DirectedFlips/Count.lean) takes the retraction, telescoping identities and load bound as hypotheses.

## Correspondence

The [audit](../lean/scripts/Audit.lean) checks the library and Solution. Comparator declarations are in the DirectedFlipsChallenge namespace.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 1 | `obstruction` | Rule out the opposite directed hit after exchanging successors. |
| Lemma 2 | `localConnected` | Preserve connectivity when the switched tails remain adjacent. |
| Lemma 3 | `recover` | Recover ordered block entries by strict records. |
| Lemma 4 | `splice` | Bound lost ordered links by deletions and insertions. |
| Lemma 5 | `reserve` | Guarantee a spare arc from the tree and endpoint count. |
| Lemma 6 | `common` | Find a common successor by density. |
| Lemma 7 | `outside` | Find an exclusive neighbor avoiding a specified vertex. |
| Lemma 8 | `saturation` | Fill the target columns when no common successor has a spare. |
| Lemma 9 | `codes` | Encode a matrix from its square of possible differences and a tag. |
| Lemma 10 | `route` | Bound the sum of squared route differences by length and congestion. |
| Theorem 11 | `transfer` | Transfer a counting Poincaré inequality along a retraction. |

## Verification boundary

The translation of graph hypotheses, construction and decoding of the component ring, legality of all exchanges on the routes, support and load bounds, spectral estimates and mixing conclusions are manuscript arguments. The local positive result treats the density range in the paper. The degree-one obstruction applies to every restriction using only head exchanges.

The [finite checks](../checks/directed.py) split all labelled directed Hamilton cycles of orders four through eight by every legal head exchange. They verify the local paths for all loopless regular digraphs with $4\le n\le5$ and $2\le d\le n-1$. At $n=6,d=2$ they verify local paths for connected graphs when the tails are adjacent or have a common successor, and decode the disconnected states. Rings of bidirected triangles and a merged pair test changes of selection across two-arc cuts, component interchanges and the merger identity.
