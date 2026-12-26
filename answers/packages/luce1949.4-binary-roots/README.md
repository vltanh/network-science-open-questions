# Recovering a binary relation from a matrix power

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/BinaryRoots/Challenge.lean) · [Comparator](lean/palomar/BinaryRoots/comparator.json)

For [Luce and Perry’s question](../../../questions/luce1949.4.json), a root is a binary matrix with zero diagonal on the given labels. Arc directions matter. The [published scaling theorem](../../literature--luce1949.4--perron.json) fixes a weighted sum of each row of every root of an irreducible power. Unique subsets attaining the target sums give uniqueness of the root. [Theorem 1](docs/paper.pdf#page=2) lets several eigenvectors distinguish the rows together. The singular example on that page is determined by each positive power.

## What the square tells us

Given $B=X^2$, put $d_i=B_{ii}$. The total of all entries of $B$ is at least $\sum_i d_i^2$. At equality, every directed root splits uniquely into a symmetric root and a digraph with no two-step walks on the labels where $d_i=0$. If there are distinct zero labels, a symmetric root and the same root with a single arc between those labels have the same square.

With at most one zero label, every root is symmetric. Its action on

$$K=\ker B+\operatorname{span}\{B^k\mathbf 1,B^kd:k\ge0\}$$

is fixed. For $r=\dim K^\perp$ there are at most $2^{\binom r2}$ labeled roots. The dimension of a linear system can give a smaller exponent. In particular, every simple graph of full walk rank is determined by its square among directed competitors.

If $r=2$, the trace of the unknown block decides whether all binary candidates passing the linear tests are roots. A nonzero trace forces a unique root. At trace zero every candidate works, assuming a root exists. [The examples](docs/paper.pdf#page=6) show the distinction even with the commutation equations imposed.

## Reproduce the checks

Use Python 3.11 or later and the toolchain in [lean-toolchain](lean/lean-toolchain). From this directory run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/roots.py
(cd lean && lake build)
python3 checks/replay.py
```

[Enumeration](checks/roots.py) groups directed matrices by their square, reconstructs the directed choices independently and checks symmetric candidates by exact elimination. The singular example uses integer coefficient vectors modulo its irreducible polynomial.

The [archive](submission.zip) holds the contents of `lean/` at its root. Extract it into an empty directory. The [manifest](lean/lake-manifest.json) pins the dependencies. [Challenge](lean/palomar/BinaryRoots/Challenge.lean) contains statement placeholders. [Solution](lean/palomar/BinaryRoots/Solution.lean) imports the proofs independently.

[Replay](checks/replay.py) assumes a trusted local build. It audits the declarations including private helpers, exports the statements and proofs, and checks them with Lean, Nanoda and verified Con-Ron. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [credits](CREDITS.md) for research and verification roles.
