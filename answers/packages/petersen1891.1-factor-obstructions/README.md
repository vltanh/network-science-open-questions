# Leaves and cycle packings in Petersen’s primitive graphs

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/FactorObstructions/Challenge.lean) · [Comparator](lean/palomar/FactorObstructions/comparator.json)

[Petersen](../../../questions/petersen1891.1.json) allows repeated edges and asks how to recognize and construct primitive regular graphs of higher odd degree. A primitive graph admits no decomposition into positive regular spanning graphs of smaller degrees. The [published solution](../../literature--petersen1891.1--leaf-criterion.json) combines the local obstruction of Fan, Liu and Liu with the factor criterion, leaf test and maximal graphs of van den Heuvel and Toft.

## How many vertices must a cycle packing miss?

Let $q$ be the minimum number of vertices missed in a connected $d$-regular graph of order $n$, with bridges and odd $d\ge5$. Write $L$ for the number of bridgeless pieces joined to the rest by one bridge, $p=3$ in multigraphs and $p=d+2$ in simple graphs. The [draft](docs/paper.pdf#page=1) gives

$$
L\ge 2+(d-2)q,\qquad n\ge pL+q.
$$

The bounds determine the range of $q$ at fixed $L$ or fixed $n$. The [joint test](docs/paper.pdf#page=14) additionally checks the residual values $r=L-2-(d-2)q$ and $s=n-pL-q$. In multigraphs with $r>0$ one needs precisely $s\ge2$ and $(d-2)s\ge r+2$ beyond the parity and nonnegativity conditions. For simple graphs with $s\le d$ there is a finite test bounded in terms of $d$. Even fixing all the leaves and the labelled bridge edges can allow [every loss up to the leaf bound](docs/paper.pdf#page=15).

## Inside a piece

[Sivashankar’s preprint](../../literature--petersen1891.1--nearly-spanning.json) bounds the loss by the degree deficit divided by $d$. This includes the numerical upper bound for simple graphs at a given order. The [structural test](docs/paper.pdf#page=4) characterizes the first obstruction without an independent majority in a piece of edge-connectivity $h\ge3$. The [weighted theorem](docs/paper.pdf#page=6) gives the sharp coefficient for interpolation with a relaxation retaining cuts of size less than $h$. The [stability estimate](docs/paper.pdf#page=10) measures the gain over the uniform packing bound by the distance from a representation by prices at full vertices.

## Verification

Use Python 3.11 or later and the pinned [Lean toolchain](lean/lean-toolchain). Run from the package root.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
```

The [Lean project](lean) proves the local tests, weighted lower bounds, stability and necessary spectrum inequalities with the stated equality cases. The [report](docs/REPORT.md) identifies which constructions and sufficiency arguments are in the manuscript. The [finite checks](checks/verify.py) use the Python standard library.

The [archive](submission.zip) contains the project at its root. Extract it into an empty directory. [Solution](lean/palomar/FactorObstructions/Solution.lean) imports the proof library independently of the statement placeholders. [Replay](checks/replay.py) assumes a trusted build, audits axiom use and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. See [credits](CREDITS.md) for roles.
