# Joint selection of actor blocks and shared dyad distributions

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/DyadProfile/comparator.json) · [Credits](CREDITS.md)

[Wasserman and Anderson](../../../questions/wasserman1987.5.json) ask how empirical dyad distributions can guide likelihood blockmodeling. For each candidate actor partition, collect the frequencies of dyad states in each ordered pair of blocks. Pool cells with similar distributions under a constraint that reversing the endpoints must reverse the law. The fitted likelihood loss is exactly a weighted sum of divergences to pooled means. The score adds separate penalties for the number of actor groups and the number of distinct ordered distributions.

The recovery bound in Section 5 applies to the global optimum with independent unordered dyads and allows structural zeros. The penalties are conservative and the exhaustive search grows rapidly. The Lean library checks the loss decomposition, separation inequalities and likelihood comparisons. The manuscript derives the joint guarantee and gives examples showing why weak signals preclude exact selection.

## Exact scoring example

The [calculation](checks/profiles.py) accepts binary directed dyads in lexicographic order of actor pairs. State codes 0, 1, 2 and 3 denote no tie, forward only, reverse only and mutual ties. In Python from the checks directory run

~~~python
from fractions import Fraction
from profiles import maxima
data = (1,0,2,1,0,2,2,1,1,2,2,2,0,2,3)
separate, joint, unpooled, penalized = maxima(6, data, 2, Fraction(2))
print(separate, joint)
~~~

The inputs are actor count, data, block limit and per-color likelihood divisor. The example uses no penalty for actor groups. The returned scores are squared to keep the arithmetic rational. Actor partitions use canonical labels starting at zero. Cell assignments in the joint solution are listed in row order. The checks compare the half-weighted score with the product using one observation per unordered dyad, test the effect of reversing every tie, exercise empty cells and verify the likelihood comparison on a finite product.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. Run from this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/profiles.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a fresh replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. The replay audits the axioms and compares fresh Challenge and Solution exports using Lean, Nanoda and verified Con-Ron.
