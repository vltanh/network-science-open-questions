# Comparing partitions by concordance on ordered tuples

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/TupleAgreement/Challenge.lean) · [Credits](CREDITS.md)

[Hubert and Arabie](../../../questions/hubert1985.3.json) compare two objects by their binary proximities to a third. For $3\le k\le n$, choose an ordered tuple of distinct objects uniformly. Compare the first two objects by their vectors of binary proximities to the remaining $k-2$, read in order. Each partition uses its first distinguishing entry. Agreement gives $+1$, disagreement gives $-1$, and a tie in either gives $0$.

Write $C,D$ for the concordance and discordance counts and $A,B$ for the counts of untied comparisons in the respective partitions. Then

$$
S=\frac{C-D}{\max(A,B)}
$$

is the difference of probabilities conditional on a decision in the partition that decides more often. For proper partitions it is a positive semidefinite kernel with permutation mean zero. It equals one exactly for equal partitions. It equals minus one exactly when each partition has a single nonsingleton block, the blocks are complementary and each has size at most $k-2$.

The denominator $J=C+D$ conditions on both comparisons being untied. Averaging these ratios over permutations can give a nonzero mean even at $k=3$. With one singleton and all other objects together in each partition, the mean is $2/n-1$. For proper partitions the absolute mean conditional on $J>0$ is at most $1-\max(A,B)/(n)_k$ for the falling factorial $(n)_k$. If $2(k-2)\ge n-1$, the largest absolute mean is $1-2/n$.

## Reproduction

Use Python 3.11 or later and the pinned [Lean project](lean). The [exact counter](checks/concordance.py) computes $A,B,C,D$ from the table in $O(n+z^2)$ arithmetic operations for $z$ occupied cells. Its tests compare against direct enumeration, check fixed-margin means and reproduce the sign change in the manuscript.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/concordance.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

For a fresh [archive](submission.zip) extraction run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" TupleAgreement.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/TupleAgreement/comparator.json) is at `palomar/TupleAgreement/comparator.json` from the archive root. The replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
