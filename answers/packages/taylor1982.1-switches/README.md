# Switching towards higher degrees in k-connected graphs

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/SafeSwitches/Challenge.lean) · [Comparator](lean/palomar/SafeSwitches/comparator.json)

In a $k$-vertex-connected simple graph with $k\ge1$, let $ux$ be an edge and $vx$ absent, with $u,v,x$ distinct. If $d(v)\ge d(u)$, one can choose $y$ so that replacing $ux,vy$ by $vx,uy$ preserves simplicity and $k$-connectivity. Consequently any label can acquire its highest-degree neighbours at a cost of one safe switch per missing neighbour.

This answers [Taylor, §4(i)](https://doi.org/10.1137/0603011) and gives a [partial answer](../../../questions/taylor1982.1.json) to the transformation question. Write the degrees as $d_1\le\cdots\le d_n$. Suppose $k\ge2$ and at least $k-2$ labels each miss at most $s$ other labels. If $d_i\ge k+i-1$ for $1\le i\le s$, the [reduction](docs/paper.pdf#page=5) gives a safe walk between any two $k$-connected realizations having the same degrees at each label. The Lean corollary takes Taylor's labelled theorem at $k=2$ as an explicit input.

For arbitrary degrees, a residual walk may produce a separator with a component missing all neighbours of the deleted vertex. Even a single directed transfer can require changing an earlier prescribed neighbourhood. The [example](docs/paper.pdf#page=6) gives both this obstruction and the failure of the transfer rule in the opposite degree direction.

## Reproduction

Use the pinned [toolchain](lean/lean-toolchain) and [dependencies](lean/lake-manifest.json). The finite checks use Python 3.11 or later and the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/switches.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [the Lean archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. The script audits the proofs and compares fresh exports using Lean, Nanoda and verified Con-Ron. See [CREDITS.md](CREDITS.md) for sources and review.
