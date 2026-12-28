# Mixing by local flips on regular graphs and spectral gaps for pair resampling

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/FlipComparison/Challenge.lean) · [Credits](CREDITS.md)

[Cooper, Dyer, Greenhill and Handley](https://arxiv.org/abs/1701.03856) use a uniform walk of length three to propose each flip. The proposed bound from any connected labelled regular graph of degree $d\ge C\log n$ is

$$t_{\rm mix}(\epsilon)=O(n^2d^2\log(n/\epsilon)),\qquad 0<\epsilon\le 1/4.$$

After $O(n^2d^2\sqrt{\log n})$ steps the graph has small nontrivial adjacency eigenvalues and controlled codegrees in the range $d\le .95n$. Marking an edge outside a closed neighborhood allows local flips to simulate an unrestricted switch. Near completeness, a remote edge in the complement supplies a shorter comparison. A separate bound using the original simulation paths covers smaller even degrees.

For all labelled simple regular graphs of either parity, with $1\le d\le n-2$, the proposed unnormalized spectral gaps have orders $n\min(d,n-1-d)$ for the distinct switch Laplacian and $n$ for pair resampling. The argument uses operator inequalities from [Short's preprint](https://doi.org/10.5281/zenodo.23295359). The exact regular Curveball gap remains open.

The [Lean library](lean/FlipComparison) proves the numbered finite estimates. The graph counts, analytic and probabilistic inputs, and the resulting asymptotic bounds are manuscript arguments.

## Reproduction

Use Python 3.11 or later and the pinned Lean project. The [checks](checks/flips.py) use exact arithmetic and the Python standard library.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/flips.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

To replay from a fresh [archive](submission.zip) extraction, run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" FlipComparison.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/FlipComparison/comparator.json) is at `palomar/FlipComparison/comparator.json` from the archive root. Replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
