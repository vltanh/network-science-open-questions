# Parallel elements in realizations of prescribed degrees

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/ParallelElements/Challenge.lean) · [Comparator](lean/palomar/ParallelElements/comparator.json)

[Hakimi’s question](../../../questions/hakimi1962.5.json) concerns loopless multigraphs realizing a prescribed positive degree list. Count every edge that shares both endpoints with another edge. On a pair of multiplicity three this gives three parallel elements and two excess copies. Optimizing the [minimum excess](../../literature--hakimi1962.5.json) or [maximum excess](../../literature--hakimi1962.5--support.json) can miss every optimizer for parallel elements.

## Maximum

Let $2m$ be the degree sum, $\ell$ the number of leaves and $D$ the largest degree at least two, with $D=0$ when there is none. The maximum parallel count is $m-C_*$, where $C_*$ is the minimum number of singleton edges. It satisfies

$$
 L\le C_*\le L+3,\qquad L=\max\{\lceil\ell/2\rceil,D+\ell-m\}.
$$

The upper endpoint occurs exactly when $m$ is odd, every degree is even and at most one degree exceeds two. The [linear scan](checks/parallel.py) finds the first feasible unit layer and constructs the other edges in bundles of two and three. Edge weights are stored as integers.

## Minimum

Reserve a simple graph whose components are trees or unicyclic graphs with an odd cycle. On reserved pairs allow unrestricted multiplicity at cost one per copy. Elsewhere allow at most one copy, free of charge. Minimizing the linear cost over the reserved graphs and their feasible capacitated perfect $b$-matchings gives the minimum number of parallel elements.

The decision problem is strongly NP-complete. Hardness persists on $n$ labels with all degrees in $[n-1,n-1+n^\eta]$ for any fixed $\eta>0$. If $E_*$ is the minimum excess, the test for at most $E_*+k$ parallel elements is fixed-parameter tractable in $k$. The [small-instance implementation](checks/parallel.py) uses exact enumeration of singleton sets to check the reservation criterion.

## Reproduce the checks

From this directory, with Python 3.11 or later and the Lean toolchain in [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/parallel.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the files of `lean/` at its root. Extract it into an empty directory for a separate build using the [pinned dependencies](lean/lake-manifest.json). [Challenge](lean/palomar/ParallelElements/Challenge.lean) holds the statement placeholders. [Solution](lean/palomar/ParallelElements/Solution.lean) imports the proofs independently.

[Replay](checks/replay.py) audits axiom dependencies, including private helpers, then compares fresh Challenge and Solution exports from the trusted local build using Lean, Nanoda and verified Con-Ron. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

See [credits](CREDITS.md) for research and verification roles.
