# Bridge counts for prescribed multigraph degrees

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/BridgeRange/Challenge.lean) · [Comparator](lean/palomar/BridgeRange/comparator.json)

[Hakimi’s noncircuit elements](../../../questions/hakimi1962.8.json) are bridges. His graphs allow parallel edges between distinct vertices and need not be connected. In particular, $(1,1,2,2)$ has a realization with one bridge, using a pair of parallel edges and a separate leaf pair. A path has three bridges. Two bridges would leave only one edge on a circuit, which is impossible.

For realizable positive degrees of sum $2m$, let $\ell$ count the ones and let $D$ be the largest degree above one, or zero if none exists. The minimum is

$$
\max\left\{\left\lceil\ell/2\right\rceil,D+\ell-m\right\}.
$$

The [connected minimum and the forest case](../../literature--hakimi1962.8--edge-connectivity.json) follow from earlier results.

## Finding all attainable counts

Delete the bridges and give each remaining component a weight equal to the number of bridge ends it used. On a singleton the weight equals the prescribed degree. On a larger block $A$ every degree must be at least two. For sum $s$ and maximum $M$ in the block, the allowed weights are $b=s-2e$ with $|A|\le e\le\min(\lfloor s/2\rfloor,s-M)$. A partition realizes $B$ bridges exactly when its weights sum to $2B$ and at least $B+1$ are positive for $B>0$. An internal realization on each block and a forest joining the blocks give a graph for every feasible count.

The [algorithm](checks/bridges.py) computes the spectrum in $O^*(2^n)$ time, with a smaller table for repeated degrees. For counts at least $n-1-k$, it suffices to work on the largest $2k$ entries and treat the rest as singletons, giving $O^*(4^k)$ time. The general threshold is strongly NP-complete even with distinct degrees. Deciding whether any bridge can occur is weakly NP-complete.

From the package directory, this example constructs a maximizing realization as an edge multiplicity table on the input positions.

```python
from checks.bridges import build, inspect, spectrum

d = [1, 1, 2, 2]
plans = spectrum(d)
assert set(plans) == {1, 3}
graph = build(d, plans[max(plans)])
assert inspect(d, graph) == (3, True)
```

## Reproduce the checks

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/bridges.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) has the contents of `lean/` at its root. Extract it into an empty directory for a separate build with the [pinned dependencies](lean/lake-manifest.json). [Challenge](lean/palomar/BridgeRange/Challenge.lean) contains statement placeholders. [Solution](lean/palomar/BridgeRange/Solution.lean) imports the proofs independently.

[Replay](checks/replay.py) audits axiom dependencies, including private helpers, then compares fresh Challenge and Solution exports from a trusted local build using Lean, Nanoda and verified Con-Ron. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [credits](CREDITS.md) for the research and verification roles.
