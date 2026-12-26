# Dense digraphs with prescribed positive diameter

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/PositiveDiameter/Challenge.lean) · [Comparator](lean/palomar/PositiveDiameter/comparator.json)

[Luce](../../../questions/luce1950.3.json) asks which directed networks on $m$ vertices and $p$ arcs have positive diameter exactly $n$. A message must reach its own sender by a nonempty walk. At $n=3$, this convention admits an additional family of maximizers with ordinary diameter two.

## Canonical cores

Suppose $3\le n<m$ and set

$$
d=m(m-1)-\binom n2-(n-2)(m-n-1)-p.
$$

A negative deficit is impossible. For $d\ge0$, take the digraphs of orders $n<h\le n+4d+3$ with positive diameter $n$ and deficit $d$ at order $h$. Retain those in which every true twin class has size at most $d+2$. True twins have the same closed in-neighborhoods and the same closed out-neighborhoods.

Each class of size $d+2$ can grow independently by adding twins. Use a total of $m-h$ new vertices. [Theorem 1](docs/paper.pdf#page=1) shows that every required graph arises once up to isomorphism. At most two classes may grow, and the resulting count is affine from order $n+4d+2$ onward. The [core order and the growth threshold](docs/paper.pdf#page=6) are sharp.

[Theorem 7](docs/paper.pdf#page=7) gives the count at deficit one. The [boundary cases](docs/paper.pdf#page=3) treat $n=2$ and $n=m$. [Theorem 8](docs/paper.pdf#page=10) shows that every arc count from the minimum for the budget $n$ through the maximum for exact positive diameter $n$ occurs. For the sparse end of that interval see the [classification by directed chains](../luce1950.2-directed-kernels/docs/paper.pdf#page=4).

## Generating examples

The [generator](checks/dense.py) uses adjacency rows as integer bit masks. It is intended for small diameter and small deficit. To count the classes and display outgoing neighbors in a representative at $m=6$, $n=4$, $p=21$, run from this directory

```sh
python3 -B - <<'PY'
import sys
sys.path.insert(0, "checks")
from dense import bits, count, representatives, upper

m, n, p = 6, 4, 21
d = upper(m, n) - p
print(count(m, n, d))
print([list(bits(row)) for row in next(representatives(m, n, d))])
PY
```

The count is $42$. For a fixed order, `classes(m, n, d)` searches the profiles directly. For repeated orders above $n\ge3$, `cores(n, d)` caches the finite search and `polynomial(n, d)` gives the multiplicity of each term $z^h/(1-z)^k$ in the [generating function](docs/paper.pdf#page=5), indexed by core order and number of eligible classes.

## Verification

Use Python 3.11 or later and the toolchain in [lean-toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
```

The [archive](submission.zip) contains the Lean project at its root. Extract it into an empty directory. The [manifest](lean/lake-manifest.json) pins the dependencies. [Solution](lean/palomar/PositiveDiameter/Solution.lean) imports the proof library independently of the [statement placeholders](lean/palomar/PositiveDiameter/Challenge.lean).

[Replay](checks/replay.py) assumes a trusted build. It audits the proof library and Solution for axioms beyond `propext`, `Classical.choice` and `Quot.sound`. It exports Challenge and Solution and runs the comparator with Lean, Nanoda and verified Con-Ron. See [credits](CREDITS.md) for roles.
