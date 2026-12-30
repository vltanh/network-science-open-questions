# Low-dimensional representations of Hashimoto's edge algebra

[Question](../../../questions/hashimoto1989.2.json) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Verification scope](docs/alignment.md) · [Credits](CREDITS.md)

For the edge algebra on the universal covering tree, the draft classifies the irreducible complex representations of degrees one and two. A choice of generator spectra in degree two gives a polynomial in one trace parameter. Its zero case leaves every parameter except zero and one. Walks of the graph give rational tests that stabilize, with a known stopping bound for the finite edge algebra only. The draft gives the multiplicities in the finite module and shows how the parameter set varies at fixed degree sequences. Expert review remains open.

The Lean proofs cover the algebraic classification in a diagonal basis, the polynomial criterion, local averaging identities and the vector equations for occurrence. The [alignment](docs/alignment.md) separates these statements from the graph arguments.

## Reproduction

Use Python 3.11 or later and the version of Lean in [lean-toolchain](lean/lean-toolchain). From this directory run the exact examples and replay the formal statements in a fresh project.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/examples.py
mkdir -p "$HOME/.local/state/agent-scratch"
replay=$(mktemp -d -p "$HOME/.local/state/agent-scratch" StarCorners.XXXXXXXX)
unzip -q submission.zip -d "$replay"
(cd "$replay" && lake build)
python3 -B checks/replay.py "$replay"
```

The examples use rational arithmetic to distinguish reduced walks from walks counted by their endpoints on the base. The replay checks shared definitions, axioms and [dependencies](docs/paper_routes.tsv). It compares the [challenge](lean/palomar/StarCorners/Challenge.lean) with the [solution](lean/palomar/StarCorners/Solution.lean) using the [comparator configuration](lean/palomar/StarCorners/comparator.json). It requires the pinned dependencies, comparator, Nanoda and verified Con-Ron.

To typeset the paper in a working copy, run `tectonic docs/paper.tex`.
