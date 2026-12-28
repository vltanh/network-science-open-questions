# Rapid mixing of local flips on regular graphs of either parity

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/OddFlips/Challenge.lean) · [Credits](CREDITS.md)

The proposed answer to [Cooper, Dyer, Greenhill and Handley, Section 1.1](https://arxiv.org/abs/1701.03856v2) is affirmative. For $3\le d\le n-1$ on the nonempty space of connected labelled simple $d$-regular graphs, the uniform walk proposal of Figure 3 has

$$t_{\rm mix}(\epsilon)=O\bigl(n^{119}(nd\log n+\log(1/\epsilon))\bigr),\qquad 0<\epsilon\le1/4.$$

A bridge can prevent the largest label from serving as a component entry. Choosing the largest label on a cycle permits recovery by records. A temporary cycle or matching supplies a connected route between nearby graphs. Connectivity of both ends of a switch gives a local detour when a direct path is unavailable.

The exponent comes from counting intermediate states by bounded edit support. The argument uses [Taylor's switching results](https://doi.org/10.1007/BFb0091828) and the [corrected unrestricted switch estimate](https://arxiv.org/abs/1203.6111).

The [Lean library](lean/OddFlips) proves the numbered finite results through the counting comparison. The graph constructions, their bounds and the mixing conclusion are manuscript arguments.

## Reproduction

Use Python 3.11 or later and the pinned Lean project. The [graph checks](checks/odd.py) use the Python standard library.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/odd.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

To replay from a fresh [archive](submission.zip) extraction, run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" OddFlips.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/OddFlips/comparator.json) is at `palomar/OddFlips/comparator.json` from the archive root. Replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
