# Self-avoiding walks invisible to percolation on spheres

[Question broadbent1957.1](../../../questions/broadbent1957.1.json) · [Draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Lean correspondence](docs/REPORT.md)

Attach two arms of length $L$ at every integer on a line. Join their tips at odd integers. An open path from a base that crosses a tip bond has already reached the farthest point of that column. Consequently the bases have equal sphere probabilities at every radius and opening probability. A walk without repeated vertices can cross the tip bond on its last step, giving the odd base two extra walks of length $L+1$.

The [draft](docs/paper.pdf) gives a sharp girth condition for recovery. It separates equality of the probability functions from equality at one value of $p$. At $p=1/2$ even a periodic tree can fail.

## Reproduce the checks

From this directory, with Python 3.11 or later and the Lean toolchain selected by [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/arms.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root. Extract it into an empty directory to build it separately. Lake uses the dependencies pinned in [the manifest](lean/lake-manifest.json). [Challenge](lean/palomar/HiddenTips/Challenge.lean) contains the statement placeholders. [Solution](lean/palomar/HiddenTips/Solution.lean) imports the proofs independently of Challenge.

[Replay](checks/replay.py) runs the axiom audit and compares fresh exports from the local build with Lean, Nanoda and verified Con-Ron. It assumes the local build is trusted. The audit includes private helpers and permits only `propext`, `Classical.choice` and `Quot.sound`. A kernel check concerns the formal statements. The [correspondence](docs/REPORT.md) explains how they relate to the mathematics.

See [credits](CREDITS.md) for research and verification roles.
