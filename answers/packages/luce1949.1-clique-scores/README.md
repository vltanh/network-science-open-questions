# Maximal cliques from odd walk counts

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/CliqueScores/Challenge.lean) · [Comparator](lean/palomar/CliqueScores/comparator.json)

[Luce and Perry](../../../questions/luce1949.1.json) ask for the maximal cliques in a symmetric binary relation $S$ with zero diagonal, given only $B=S^3$. A [formula from published identities](../../literature--luce1949.1--residues.json) sums weighted residues of a quotient of determinants. The following test uses matrix products and comparisons.

## A common score for every candidate

On $q\ge1$ labels, set $Y=B/q^2$ and $Z=B^2/q^6$. Repeat the simultaneous update

$$
H=(4I-Z)/3,\qquad (Y,Z)\gets(YH,ZH^3)
$$

for $6(1+\lfloor\log_2(2q^2)\rfloor)$ rounds. A set $C$ of size $m$ passes when

$$
\sum_{i,j\in C}Y_{ij}>m(m-1)-1.
$$

Select the passing sets with $m\ge3$ for which no extension by one label passes. The sum differs from twice the induced edge count by at most $1/2$. A missing edge costs two, so the comparison detects completeness. Restricting the input to $C$ before doing the products can hide a missing edge, even with the full diagonals of $S^2$ and $S^3$ and the principal square block on $C$.

[Theorems 3 and 5](docs/paper.pdf#page=4) give the formula for every positive odd exponent, including singular inputs, and a dyadic evaluation with score error at most $3/4$. The number of rounds and the required fractional precision both grow logarithmically in the order for a fixed exponent. If each measurement error has magnitude below $1/2$, round the input to integers first. At equality, different clique families can yield the same observation for every order at least five.

## Use the integer implementation

[The calculation](checks/cliques.py) takes an integer matrix $B=S^p$ and an odd positive integer $p$. Labels start at zero. For a triangle the cube gives the following result.

```python
from checks.cliques import cliques

B = [[2, 3, 3], [3, 2, 3], [3, 3, 2]]
assert cliques(B, 3) == {(0, 1, 2)}
```

The example function enumerates subsets. For a single candidate, use `grid_state(B, p)` to get a numerator matrix $M$ and denominator $D$. Compare `block(M, C)` with $D(m(m-1)-1)$ for the candidate and apply the same rule to each extension with its own size. Listing the entire family can require exponential output.

## When only the principal blocks are visible

[Theorem 8](docs/paper.pdf#page=9) gives a local test when a candidate $C$ omits at most three labels. [The function `local_status`](checks/locality.py) takes the principal blocks of $S^2$ and $S^3$ on $C$ and the number of omitted labels. It uses $O(|C|^2)$ operations. The return value `None` identifies the only ambiguity. A triangle component and an independent triple attached to an outside triangle by all pairs except a perfect matching can give the same blocks on six labels. In that case the degree of any outside label resolves the ambiguity.

```python
from checks.locality import local_status

B = [[2, 3, 3], [3, 2, 3], [3, 3, 2]]
square = [[2, 1, 1], [1, 2, 1], [1, 1, 2]]
assert local_status(square, B, omitted=3) is None
assert local_status(square, B, omitted=3, outside_degree=2)
assert not local_status(square, B, omitted=3, outside_degree=4)
```

With at least four omissions, for each candidate size at least three there are examples where even the full diagonals of both powers fail to decide the question.

## Reproduce the checks

From this directory use Python 3.11 or later and the toolchain in [lean-toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/cliques.py
python3 checks/locality.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root. Extract it in an empty directory. Lake uses the dependencies pinned in [the manifest](lean/lake-manifest.json). [Challenge](lean/palomar/CliqueScores/Challenge.lean) gives statements with placeholders. [Solution](lean/palomar/CliqueScores/Solution.lean) imports the proofs independently of Challenge.

[Replay](checks/replay.py) assumes a trusted local build. It audits the axioms of the proofs and their private helpers and compares fresh exports with Lean, Nanoda and verified Con-Ron. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [credits](CREDITS.md) for research and verification roles.
