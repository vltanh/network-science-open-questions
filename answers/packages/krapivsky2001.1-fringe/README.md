# Descendant sizes in growing random trees

[Question](../../../questions/krapivsky2001.1.json) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Verification scope](docs/alignment.md) · [Credits](CREDITS.md)

Krapivsky and Redner ask whether the in-component frequencies of a growing tree are proportional to the inverse square of the size. The draft gives strictly increasing attachment weights asymptotic to the degree with limiting mass $4/(9s^2(\log s)^2)$ to leading order. When the ratio of weight to degree has a finite limit, the draft determines the inverse-square coefficient and proves that the logarithmic exponent is $-2$. Expert review remains open.

Lean checks the harmonic kernel, its discounted birth products and the stopped recursion through the vanishing of the inverse-square coefficient. The link to graph frequencies and the sharper asymptotic use the manuscript arguments.

## Reproduction

Use Python 3.11 or later and the Lean version in [lean-toolchain](lean/lean-toolchain). Run these commands in the package directory.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/fringe.py
mkdir -p "$HOME/.local/state/agent-scratch"
replay=$(mktemp -d -p "$HOME/.local/state/agent-scratch" FringeLaw.XXXXXXXX)
unzip -q submission.zip -d "$replay"
(cd "$replay" && lake build)
python3 -B checks/replay.py "$replay"
```

The finite checks use rational arithmetic. The replay compares the [challenge](lean/palomar/FringeLaw/Challenge.lean) and [solution](lean/palomar/FringeLaw/Solution.lean) with the [comparator](lean/palomar/FringeLaw/comparator.json), checks shared definitions, axioms and [dependencies](docs/paper_routes.tsv), and requires the pinned dependencies, comparator, Nanoda and verified Con-Ron.

To typeset the manuscript in a working copy, run `tectonic docs/paper.tex`.
