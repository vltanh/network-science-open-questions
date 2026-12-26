# Balancing outdegrees in finite random nets

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/BalancedNets/Challenge.lean) · [Comparator](lean/palomar/BalancedNets/comparator.json)

[Solomonoff and Rapoport](../../../questions/solomonoff1951.1.json) define weak connectivity as the expected fraction of vertices reached from a fixed seed by directed paths. [Solomonoff (1952), equation (8)](https://doi.org/10.1007/BF02477714) gives the exact transition for constant integer outdegree. The [literature answer](../../literature--solomonoff1951.1--tracing.json) explains how to read the final count when a path reaches the last vertex at distance $N-1$.

## A fixed budget of lines

Write a list of nonnegative outdegrees with a fixed sum, then assign the entries uniformly without replacement to the vertices. Each line draws a destination independently from a common distribution. More generally, each draw can return a random subset of destinations.

Moving a draw from a larger entry to a smaller entry increases or preserves the probability of reaching any specified target set from any specified seed set by any time limit. For positive time, nonempty disjoint sets and a transfer across a gap of at least two, the gain is strict whenever a draw can both hit and miss the target set with positive probability. [Theorem 1](docs/paper.pdf) bounds the gain from below. The bound is attained when every vertex except a single target is a seed.

For ordinary uniform lines and a nonempty proper seed set, the expected reached fraction is largest exactly when degrees differ by at most one. It is smallest exactly when all lines have one source. These statements hold for every positive horizon and hence for eventual reachability. The probability of reaching at least a given number of vertices can move in the opposite direction.

## Exact calculation and proof checks

From this directory, use Python 3.11 or later and the toolchain selected by [lean-toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/tracing.py
(cd lean && lake build)
python3 checks/replay.py
```

[Tracing](checks/tracing.py) compares the history-dependent computation with exhaustive enumeration of finite nets. It uses exact rational arithmetic. For $N=4$ and outdegree $2$ the weak connectivity is $823/1024$.

The [archive](submission.zip) has the contents of `lean/` at its root. Lake uses [pinned dependencies](lean/lake-manifest.json). [Challenge](lean/palomar/BalancedNets/Challenge.lean) contains statement placeholders. [Solution](lean/palomar/BalancedNets/Solution.lean) imports the proofs independently of Challenge. [Replay](checks/replay.py) assumes a trusted local build, audits axiom dependencies including private helpers and compares fresh exports using Lean, Nanoda and verified Con-Ron.

[Credits](CREDITS.md) identify the research and verification roles.
