# Slow mixing of local flips and a cutoff profile on perfect matchings

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/FlipProfiles/Challenge.lean) · [Credits](CREDITS.md)

For the [uniform walk flip chain](https://arxiv.org/abs/1701.03856v2) on connected simple labelled graphs of even degree $4\le d\le n-2$ let $s=n-1-d$. The proposed lower bound for every fixed $0<\epsilon<1$ is

$$t_{\rm mix}(\epsilon)=\Omega\!\left(nd\log n\max\{1,d/s\}\right).$$

The proposed $O(nd\log n)$ upper bound in Section 4.3 therefore fails whenever $1\le s=o(n)$. For fixed $d$ the lower bound has order $n\log n$, and the matching upper bound is open.

If $s=1$, a successful walk rewires the missing perfect matching. At times $\tfrac14 nd^2(\log n+c+o(1))$ the proposed limiting distance is

$$d_{\rm TV}\big(\operatorname{Pois}((1+e^{-c})/2),\operatorname{Pois}(1/2)\big).$$

The [known rewiring cutoff](https://arxiv.org/abs/2108.11890v2) gives the leading time after accounting for rejections. The profile proof approximates the likelihood by a function of the overlap with the initial matching.

The [Lean library](lean/FlipProfiles) proves the numbered finite estimates and the profile criterion under atom convergence and likelihood approximation. The graph, spectral and likelihood arguments and the resulting mixing bounds are manuscript proofs.

## Reproduction

Use Python 3.11 or later and the pinned Lean project. The [exact checks](checks/profiles.py) use the Python standard library.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/profiles.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

To replay from a fresh [archive](submission.zip) extraction, run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" FlipProfiles.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/FlipProfiles/comparator.json) is at `palomar/FlipProfiles/comparator.json` from the archive root. Replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
