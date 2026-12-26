# Sparse directed networks with short positive returns

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/DirectedKernels/Challenge.lean) · [Comparator](lean/palomar/DirectedKernels/comparator.json)

[Luce](../../../questions/luce1950.2.json) asks which networks on $m$ vertices and $2m-n$ arcs carry a message to every vertex, including its sender, in at most $n$ positive steps. The count $2m-n$ is the smallest possible exactly when $n\le3$ or $m-n\le2$. At $n=3$ the extremizers are fans, their reversals, and transitive triangles supplemented with prescribed two-arc paths. At order three the directed cycle suffices.

## How to generate the networks

Put $r=p-m$ for $p$ arcs, and $s=m-n$. At Luce’s prescribed count $r=s$. At $r=0$ the only strong network is a cycle.

1. For $r>0$ take a strong directed multigraph with $k\le2r$ vertices, $k+r$ links and total degree at least three everywhere. Each link expands to a directed path with fresh internal vertices. A loop needs length at least two. At most one unit link is allowed per ordered pair.
2. For $s>0$ give the links lengths from $1$ through $s+1$. Retain an assignment when the [distance table](docs/paper.pdf#page=3) gives a maximum at most the sum of the lengths minus $r+s$.
3. Independently stretch each occurrence of $s+1$ to any length at least $s+1$. Keep expansions of total length $p$ and identify isomorphic assignments.

At $s=0$ all legal strong expansions qualify. For exact diameter $n$, require the test at $s$ and failure at $s+1$. The cutoff $s+2$ suffices for both. [Proposition 3](docs/paper.pdf#page=5) gives examples of the same order and size showing both cutoffs are sharp.

The [Python generator](checks/hearts.py) produces adjacency lists. Its explicit enumeration of hearts and automorphisms is intended for small excess. For example, from this directory run

```sh
python3 -B - <<'PY'
import sys
sys.path.insert(0, "checks")
from hearts import minimum, representatives

print(minimum(7, 4))
print(next(representatives(7, 4, p=9, exact=True)))
PY
```

The minimum here is nine arcs. The unique minimizing class consists of directed triangles sharing a vertex. The [generating function](docs/paper.pdf#page=11) counts all classes for fixed $r,s$.

## Verification

Use Python 3.11 or later and the toolchain selected by [lean-toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
python3 -B checks/series.py
(cd lean && lake build)
python3 -B checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root. Extract it into an empty directory. The [Lake manifest](lean/lake-manifest.json) pins the dependencies. [Challenge](lean/palomar/DirectedKernels/Challenge.lean) has statement placeholders. [Solution](lean/palomar/DirectedKernels/Solution.lean) imports the proofs independently.

[Replay](checks/replay.py) assumes a trusted local build. It audits axiom use, exports Challenge and Solution afresh, and runs the comparator with Lean, Nanoda and verified Con-Ron. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. See [credits](CREDITS.md) for research and verification roles.
