# Small cuts in uniform labelled pseudographs

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/PseudoCuts/Challenge.lean) · [Credits](CREDITS.md)

**A uniform labelled cubic pseudograph is 3-connected with limiting probability $e^{-4}$.** A loop leaves only one neighbor. A double edge also lowers the number of distinct neighbors below three. Both defects have a different weight under a random pairing of labelled half-edges.

[Wormald's question](../../../questions/wormald1981.1.json) asks for connectivity estimates with loops and multiple edges allowed. Prescribe a degree vector with even sum and $3\le d_i\le R$ for fixed $R$. Count every labelled pseudograph once.

* Except with probability $O_R(1/n)$, vertex connectivity equals the minimum number of distinct other neighbors.
* Let every degree be at least $r\ge3$ and let $L$ be the number of vertices of degree $r$ or $r+1$. The probability that $r$-connectivity fails lies between $L/((R+1)n)$ and $C_R(1+L)/n$ for large $n$. Thus $r$-connectivity holds with high probability exactly when $L=o(n)$.
* For fixed $k$, cyclic edge and vertex $k$-connectivity both agree with the test that every cycle has vertex weight at least $k$, assigning $d_i-2$ to vertex $i$. The probability of a disagreement is $O_{R,k}(1/n)$. A loop is a cycle of length one and two parallel edges form a cycle of length two. In the regular case the test is girth at least $\lceil k/(r-2)\rceil$.

The [Lean development](lean/PseudoCuts) proves the finite counting bounds. The regular limiting constants in Section 6 of the manuscript use published enumeration formulas.

## Reproduction

Use Python 3.11 or later and the Lean toolchain and dependencies pinned in [lean](lean). From the package directory run

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/graphs.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

For a fresh extraction run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" PseudoCuts.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [archive](submission.zip) contains the Lean project. The [comparator](lean/palomar/PseudoCuts/comparator.json) is at `palomar/PseudoCuts/comparator.json` from its root. The replay compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
