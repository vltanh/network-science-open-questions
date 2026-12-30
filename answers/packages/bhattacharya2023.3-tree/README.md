# Finite tests for higher-order fluctuations of graph counts

[Question](../../../questions/bhattacharya2023.3.json) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Verification scope](docs/alignment.md) · [Credits](CREDITS.md)

The draft gives finite tests for a graphon on which a motif count has principal degree at least three and density strictly between zero and one. The tests cover bipartite graphs with a bridge and complete multipartite graphs. Their size can be very large. For trees on a graphon of constant degree there is a shorter test using the distance polynomial. Double stars with $2r$ and $2r+3$ leaves at their centers pass it on the balanced complete $(r+1)$-partite graphon.

Lean checks the separation and cardinality estimates for binary rows with a given sample representation, the Hilbert space diagonal and equality arguments and the double star polynomial identity. Establishing the row hypotheses in the graphon setting, the finite reductions and the spectral interpretation are manuscript arguments. The general classification remains open. The draft awaits expert review.

## Reproduction

Use Python 3.11 or later and the Lean version in [lean-toolchain](lean/lean-toolchain). Run these commands in the package directory.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/profiles.py
mkdir -p "$HOME/.local/state/agent-scratch"
replay=$(mktemp -d -p "$HOME/.local/state/agent-scratch" BridgeRows.XXXXXXXX)
unzip -q submission.zip -d "$replay"
(cd "$replay" && lake build)
python3 -B checks/replay.py "$replay"
```

The finite checks use rational arithmetic. The replay compares the [challenge](lean/palomar/BridgeRows/Challenge.lean) and [solution](lean/palomar/BridgeRows/Solution.lean) with the [comparator](lean/palomar/BridgeRows/comparator.json), checks shared definitions, axioms and [dependencies](docs/paper_routes.tsv), and requires the pinned dependencies, comparator, Nanoda and verified Con-Ron.

To typeset the manuscript in a working copy, run `tectonic docs/paper.tex`.
