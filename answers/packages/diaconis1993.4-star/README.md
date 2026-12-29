# The spectral gap of discrete exclusion on a star

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/StarClock/comparator.json) · [Credits](CREDITS.md)

[Diaconis and Saloff-Coste](../../../questions/diaconis1993.4.json) ask about the gap for $r$ particles on the star. For $2\le r<n$ the draft gives the exact second eigenvalue. Degree selection gives a gap asymptotic to $1/(2r)$ uniformly in $n$. Uniform particle choice gives $1/r^2$ to leading order. The proof uses exchanges of leaves.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain here.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/star.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The finite checks use integer arithmetic for stars with $3\le n\le8$ and all $2\le r<n$. For a clean replay, extract [the archive](submission.zip) in an empty directory, run `lake build` there and run `python3 -B checks/replay.py /path/to/extracted/project` here. This audits axioms and replays the comparison with Lean, Nanoda and verified Con-Ron. The formal theorems concern the layer equations and the exact expression for the gap.
