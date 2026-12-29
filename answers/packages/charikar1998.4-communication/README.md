# Hardness of communication spanning trees on complete bipartite metrics

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/TreeDemand/comparator.json) · [Credits](CREDITS.md)

[Charikar, Chekuri, Goel and Guha](../../../questions/charikar1998.4.json) ask for approximation hardness when the demands on pairs may vary. The edge lengths determine tree distances. The demand matrix is a separate input.

The draft gives a Max SNP-hardness reduction on the unit graph $K_{3,n-3}$ and on the complete graph with its shortest-path metric. All demands are strictly positive. Both versions permit an additional radius bound of two from a designated center. For a cubic maximum cut source, the demands belong to $\{1/(2n^2),1,2,6\}$. An unrestricted-degree source gives NP-hardness of every fixed approximation ratio below $1+1/1139$. The sharp approximation threshold remains unknown.

Each ordinary vertex takes the label of its first terminal ancestor in a returned tree. Parents of nonroot terminals account for every possible deficit in the prices of the decoded labels. Replicating the cut instance while keeping the terminals common makes this error small compared with the cut loss.

Lean checks the tuple prices, the parent and distance inequalities, the total error and the numerical approximation transfer. The host interpretation, reduction and complexity conclusions are manuscript arguments. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/demand.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The test enumerates complete-metric trees through order six and all spanning trees of the unit bipartite host for a single edge and one copy. The latter enumeration verifies that unrestricted optima can beat the canonical cost before replication. The test constructs canonical trees for complete cut sources through order four and checks arbitrary trees from a fixed random seed.

For a fresh replay, extract [the archive](submission.zip) in an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
