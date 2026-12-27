# Prescribed polynomial factors in the growth of sub-Cayley trees

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/LevelGrowth/Challenge.lean) · [Comparator](lean/palomar/LevelGrowth/comparator.json)

For every integer $q\ge2$ and all real $A>0$ and $\gamma>1$, the construction gives a bounded-degree sub-Cayley tree with at least $q$ children at each vertex and

$$\lim_{n\to\infty}\frac{c_n}{q^n n^{\gamma-1}}=A,$$

where $c_n$ is the size of level $n$. Taking $A=1$ answers the [example question](../../../questions/lawler1988.3.json) of [Lawler and Sokal](https://doi.org/10.1090/S0002-9947-1988-0930082-9). The lattice self-avoiding walk problem is separate.

For $\gamma=2$ and $A=1$, use words on $q$ colours with at most one position marked. Each position can carry the mark, or it can be absent, giving $(n+1)q^n$ choices. For smaller exponents the [marker construction](docs/paper.pdf#page=2) selects which words can begin with the mark. It realizes every integral level sequence starting at one for which $c_n/q^n$ is nondecreasing and concave. The [rounding bound](docs/paper.pdf#page=3) controls the error for real profiles.

The Lean proofs follow the manuscript. The [report](docs/REPORT.md) relates the word representation to rooted trees and describes the scope of the formal claims.

## Reproduction

Use the pinned [toolchain](lean/lean-toolchain) and [dependencies](lean/lake-manifest.json). The finite checks need Python 3.11 or later and the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/trees.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a fresh build, extract the [Lean archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit and compare fresh exports with Lean, Nanoda and verified Con-Ron. See [CREDITS.md](CREDITS.md) for sources and review.
