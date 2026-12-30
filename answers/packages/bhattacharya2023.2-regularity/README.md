# Stability of degree regularity from rooted star counts

[Question](../../../questions/bhattacharya2023.2.json) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Verification scope](docs/alignment.md) · [Credits](CREDITS.md)

Does two-star regularity imply constant degree? [He](https://worldresearchstate.com/research/papers/WRS-P012199/v/1/) proves this in a preprint and gives the sharp cutoff for larger stars. The draft derives the integral estimate $\|d-r\|_2^2\le\|S_2-3r^2\|_1$ with $r=\|d\|_2$, where $S_2$ sums the rooted densities. The constant is optimal. For larger stars the draft gives sharp upper bounds on the degree ratio, maximum degree and degree range when the profile is constant and the degree varies.

Lean checks the integral inequality, endpoint comparisons and star classification. The optimality arguments, degree extrema for larger stars and further norms are manuscript proofs. Expert review remains open.

## Reproduction

Use Python 3.11 or later and the Lean version in [lean-toolchain](lean/lean-toolchain). Run these commands in the package directory.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/stars.py
mkdir -p "$HOME/.local/state/agent-scratch"
replay=$(mktemp -d -p "$HOME/.local/state/agent-scratch" StarDegree.XXXXXXXX)
unzip -q submission.zip -d "$replay"
(cd "$replay" && lake build)
python3 -B checks/replay.py "$replay"
```

The finite checks use rational arithmetic. The replay compares the [challenge](lean/palomar/StarDegree/Challenge.lean) and [solution](lean/palomar/StarDegree/Solution.lean) with the [comparator](lean/palomar/StarDegree/comparator.json), checks shared definitions, axioms and [dependencies](docs/paper_routes.tsv), and requires the pinned dependencies, comparator, Nanoda and verified Con-Ron.

To typeset the manuscript in a working copy, run `tectonic docs/paper.tex`.
