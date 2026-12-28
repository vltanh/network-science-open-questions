# Simultaneous complex components in the random graph process

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/BirthWidth/Challenge.lean) · [Comparator](lean/palomar/BirthWidth/comparator.json)

For the random graph and multigraph processes, let $P_\ell$ be the limiting probability that at most $\ell$ components with positive excess ever coexist. The [question](../../../questions/janson1993.3.json) asks about closed forms for $\ell\ge2$.

The paper gives a Fredholm determinant indexed by partitions into fewer than $\ell$ parts. Its entries are finite sums. For $\ell=2$ a single sum suffices for each entry. A reduction to elementary or familiar scalar special functions remains open.

Stopping the limiting process at total excess $R$ gives a probability $S_R$ with

$$
0 \le S_R-P_\ell \le
 \frac{3^{\ell-1}(R-\ell)!}{\ell\,\ell!\,6^\ell R!}
 \quad (R\ge\ell),\qquad
 S_R-P_\ell\sim\frac{P_\ell}{\ell!}\left(\frac{5}{36R}\right)^\ell.
$$

Lean proves the colored recursion and uniqueness, a finite determinant identity, a weighted norm bound and conditional limit and truncation results. The passage from graph histories to the determinant and the verification of the loss estimates are manuscript arguments.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/verify.py) compare partition inversion with direct transitions, test determinants and their minors against integer histories and print outward-rounded probability intervals. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
