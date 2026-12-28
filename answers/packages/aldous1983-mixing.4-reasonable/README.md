# A criterion for polynomial mixing of card shuffles

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/ShuffleCriterion/Challenge.lean) · [Comparator](lean/palomar/ShuffleCriterion/comparator.json)

[Aldous](../../../questions/aldous1983-mixing.4.json) asks which shuffles mix in polynomial time. A sequence of step laws $p_n$ on $S_n$ does so if and only if there are fixed $c,d>0$ such that, for all sufficiently large $n$, every set of moves with mass greater than $1-n^{-c}$ includes both parities and has undirected diameter at most $n^d$.

The comparison works for arbitrary probabilities, including asymmetric laws supported on exponentially many moves. It uses a cyclic time coordinate and words with equally many positive and negative letters. A test using relative transpositions only needs short paths on ordered pairs of positions. The manuscript gives a random matching example and a consequence of an external [polynomial diameter preprint](https://hexagonmath.org/2612.04299v2).

The [scope report](docs/REPORT.md) explains the numbered statements and the separate manuscript deductions. See the [credits](CREDITS.md) for provenance.

## Reproduction

Use the [pinned toolchain](lean/lean-toolchain), [dependencies](lean/lake-manifest.json) and Python 3.11 or later with the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/shuffles.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From the package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports with Lean, Nanoda and verified Con-Ron.
