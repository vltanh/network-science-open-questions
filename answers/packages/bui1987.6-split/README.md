# Flow recovery of hypergraph bisections and recursive graph decompositions

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Finite checks](checks/split.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/SplitTree/comparator.json) · [Credits](CREDITS.md)

[Bui et al.](../../../questions/bui1987.6.json) suggest extending their average-case bisection results to hypergraphs and recursively decomposable graphs. The draft studies uniform simple labelled objects in the following models. The input contains no distinguished partition.

* Fix degree $d\ge3$ and arity $k\ge3$. On $2n$ vertices condition on minimum bisection width $b=o(n^{1-1/\lceil d/2\rceil})$. Each split hyperedge counts once, however uneven the split.
* Fix degree $d\ge5$, $L=2^h$, $s=L^6$ and $N=Ls$. Condition on existence of a balanced binary hierarchy down to blocks of size $s$. At size $m>s$ at most $2\lfloor\sqrt m/2\rfloor$ edges of the induced graph may join the children.

The proposed polynomial-time algorithm uses lazy walks and directed cuts to recover the unique minimizing hypergraph bisection or the bottom blocks of the graph hierarchy with high probability. Counts between blocks then determine the tree. The draft proves saturation of all prescribed budgets and uniqueness of every constrained minimum bisection in the graph model. The proof concerns these distributions. Other bifurcators, hereditary separators and lower-bound certificates are outside its scope.

## Reproduction

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/split.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

To check the [archive](submission.zip), extract it into an empty directory, run `lake build` there and then run `python3 -B checks/replay.py /path/to/extracted/project` here. The replay uses Lean, Nanoda and verified Con-Ron.

The finite checks compare the network objective with exhaustive cuts, the slot formula with direct pairing counts, and the whole-block margins with finite examples. Lean checks the numbered finite statements. Probability estimates, graph recovery, conditioning and complexity remain manuscript arguments.
