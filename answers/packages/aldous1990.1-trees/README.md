# Tree words and first entrances on complete bipartite graphs

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/BipartiteWalk/Challenge.lean) · [Credits](CREDITS.md)

**Fix the words and sample the walk discoveries conditional on that tree.** Uniform words instead give the full law of [Aldous's Algorithm 4](../../../questions/aldous1990.1.json), including its branch labels. A tree has a unique code. Its possible growth histories generally have different probabilities.

Take $K_{m,n}$ with sides $A,B$ and root $r\in A$. The free words belong to $A^{n-1}\times B^{m-1}$. Append $r$ to the first word. Repeatedly remove the least remaining nonroot absent from both words, using the next letter on the opposite side as its parent.

Start with a uniform mark on each side, independently of one another and the words. At every discovery, draw a uniform pair of opposite labels with at least one unseen. [Section 4](docs/paper.pdf#page=3) gives the reversible update. It records the branch, parent, newly discovered vertex and a spare symbol. For a specified history and final state the input multiplicity is the product of the spare alphabet sizes.

The notation $m,n$ at an update means the sizes of the current and opposite sides respectively, with $i,j$ covered. Branch (c) of the walk has probability $j(m-i)/(mn-ij)$. On page 454 of [Aldous (1990)](https://doi.org/10.1137/0403039) the printed numerator is $j(n-j)$. On $K_{2,1}$ starting at the lone vertex the printed branches all vanish at the second discovery.

## Example

In [the Python implementation](checks/trees.py), labels start at zero and the first side comes first. On $K_{2,2}$ rooted at $0$, free words $(0)$ and $(2)$ give the tree with parents $0$ for $2,3$ and $2$ for $1$. From the package directory run

```sh
PYTHONPATH=checks python3 -B - <<'PY'
from random import Random
from trees import Bipartite

graph = Bipartite(2, 2)
for branch, parent, child in graph.sample(0, [0], [2], Random(451)):
    print(branch, parent, child)
PY
```

## Reproduction

Use Python 3.11 or later and the pinned [Lean project](lean). The test program exhausts finite input choices and solves the walk equations over the rationals.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/trees.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

For a fresh [archive](submission.zip) extraction run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" BipartiteWalk.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/BipartiteWalk/comparator.json) is at `palomar/BipartiteWalk/comparator.json` from the archive root. The replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
