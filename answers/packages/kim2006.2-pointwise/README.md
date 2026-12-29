# Pointwise uniformity beyond the cube-root scale in the Steger–Wormald algorithm

[AMS manuscript](docs/paper.pdf) · [Source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/RankTilt/comparator.json) · [Credits](CREDITS.md)

For $1\le d<n$ with even $nd$ and $d=o(\sqrt{n/\log n})$, the draft proposes that every simple labelled $d$-regular graph has relative sampling error $o(1)$ under the Steger–Wormald algorithm with restarts. This would refute the [cube-root prediction](../../../questions/kim2006.2.json) in the pointwise sense. For example, even degrees of order $n^{2/5}$ meet the hypotheses. The sharp upper end of the pointwise range remains unresolved.

The proof compares the weights of edge orders using a smooth approximation to the log likelihood. An exchange of ranks bounds the probability of prescribed assignments under this change of measure. Centred terms are controlled by averaging over disjoint swaps. When the process is nearly blocked, a vertex cover of a large part of the remaining graph bounds the weight of the order.

[Lean](docs/alignment.md) checks finite product, swap, exponential, polynomial, covering and normalization inequalities. The graph combinatorics, estimates for tilted orders, moment summation and pointwise asymptotic theorem are manuscript arguments.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). Run these commands from the package directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/orders.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For an isolated replay, extract the [archive](submission.zip) in an empty directory. Run `lake build` there, then `python3 -B checks/replay.py /path/to/extracted/project` from this package directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [finite tests](checks/orders.py) compare exact one-run probabilities from the transitions and the path formula, check the forbidden-pair expansion and exercise the singular case on $K_6$. They test rank exchanges by enumeration and use floating point for the exponential estimates.
