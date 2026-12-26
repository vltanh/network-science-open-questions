# When is the connective bound for percolation sharp?

[Question](../../../questions/broadbent1957.2.json) · [Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md)

[Broadbent and Hammersley, Example 6](https://doi.org/10.1017/S0305004100032680), allow a single forward bond between consecutive integers. There is one self-avoiding walk of every length from every vertex. The endpoint is $p=e^{-\kappa}=1$, so infinitely many vertices are wet. The [line example](../../literature--broadbent1957.2--directed-line.json) settles the universal question as printed.

## The nontrivial endpoint

Write $\mu=e^\kappa>1$. For an infinite connected locally finite quasi-transitive simple undirected graph, the draft gives
$$
p_c=1/\mu\quad\Longleftrightarrow\quad
\text{the spanning forest of bridges has exactly one infinite component}.
$$
This holds for bond and site percolation. On a vertex-transitive graph equality forces a tree. In the strict case the expected cluster size remains finite a little above $1/\mu$. In both cases there is almost surely no infinite open cluster at $1/\mu$.

The [published exponential-growth result](../../literature--broadbent1957.2--critical-growth.json) and the [preprint on critical extinction](../../literature--broadbent1957.2--quasi-transitive.json) concern the threshold itself. The classification has a separate proof.

## Directed crystals

Delete the bonds between strongly connected components and the bridges inside them. At $1/\mu$, almost surely every infinite open self-avoiding walk from a fixed source eventually stays in a single remaining block. This yields extinction for finite blocks and for blocks with bounded directed replacement paths. The bound can vary from block to block. The general case of positive $\kappa$ remains open.

## Reproduce the checks

From this directory, with Python 3.11 or later and the Lean toolchain selected by [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/bridges.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root. Extract it into an empty directory to build it separately. Lake uses the dependencies pinned in [the manifest](lean/lake-manifest.json). [Challenge](lean/palomar/PercolationEndpoint/Challenge.lean) contains the statement placeholders. [Solution](lean/palomar/PercolationEndpoint/Solution.lean) imports the proofs independently of Challenge.

[Replay](checks/replay.py) runs the axiom audit and compares fresh exports from the local build with Lean, Nanoda and verified Con-Ron. It assumes the local build is trusted. The audit includes private helpers and permits only `propext`, `Classical.choice` and `Quot.sound`. A kernel check concerns the formal statements. The [correspondence](docs/REPORT.md) explains how they relate to the mathematics.

See [credits](CREDITS.md) for research and verification roles.
