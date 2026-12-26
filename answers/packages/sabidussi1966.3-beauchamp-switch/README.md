# A leaf switch can lower the Beauchamp index

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/BeauchampSwitch/Challenge.lean) · [Comparator](lean/palomar/BeauchampSwitch/comparator.json)

[Sabidussi’s question](../../../questions/sabidussi1966.3.json) asks about the sum of reciprocal distance sums on a tree. The answer is negative. Take a path on 14 vertices, join its seventh vertex $x$ to a new vertex $w$ and attach 12 leaves to $w$. Moving a leaf from $w$ to $x$ lowers the index. The recipient $x$ is the unique median.

## The boundary

- The index strictly increases under every admissible switch to a median through diameter three. A family at diameter four reverses the inequality at every order $8m+41$ for integers $m\ge0$.
- Let $xw$ be an edge and suppose every other neighbor of $w$ is a leaf. Write $g=s(w)-s(x)$. If $g\ge0$ and $\deg(w)\le\deg(x)+g+2$, moving such a leaf to $x$ strictly increases the index. The rest of the graph can contain cycles.
- The earliest failures occur at order $20$ for a median and $27$ for a unique median. Lean verifies the examples. The [integer calculation](checks/orders.py) and the argument in §§4–5 of the draft give the lower bounds.
- If all off-path branches move together along an unbranched path, with a nonempty attachment at the receiving end, the index strictly increases. Section 6 applies a formal comparison of pairs of scores to this graph operation.

## Reproduce the checks

From this directory, with Python 3.11 or later and the Lean toolchain selected by [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/trees.py
python3 checks/orders.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root. Extract it into an empty directory to build it separately. Lake uses the dependencies pinned in [the manifest](lean/lake-manifest.json). [Challenge](lean/palomar/BeauchampSwitch/Challenge.lean) contains the statement placeholders. [Solution](lean/palomar/BeauchampSwitch/Solution.lean) imports the proofs independently of Challenge.

[Replay](checks/replay.py) runs the axiom audit and compares fresh exports from the local build with Lean, Nanoda and verified Con-Ron. It assumes the local build is trusted. The audit includes private helpers and permits only `propext`, `Classical.choice` and `Quot.sound`. A kernel check concerns the formal statements. The [correspondence](docs/REPORT.md) explains how they relate to the mathematics.

See [credits](CREDITS.md) for research and verification roles.
