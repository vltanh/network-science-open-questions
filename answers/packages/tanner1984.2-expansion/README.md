# Small-set expansion at the order of a generalized quadrangle

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/QuadrangleLift/Challenge.lean) · [Comparator](lean/palomar/QuadrangleLift/comparator.json)

The symplectic generalized quadrangle over $\mathbb F_{17}$ has degree $18$ and $5220$ points and lines on the respective sides. Some $36$ points meet just $324$ lines. A simple regular lift of $K_{18,18}$ with the same side size has more than $9|S|$ neighbors for every nonempty set $S$ of at most $36$ vertices on either side.

The comparison addresses [Tanner's surmise](../../../questions/tanner1984.2.json) at a fixed cap on the size of the input set. It disproves universal optimality. The existence of some other optimal geometry for given parameters is a distinct question.

At degree $d$, side size $d((d-1)^2+1)$ and cap $2d$, the draft gives the asymptotic optimum

$$
d-(2+o(1))\frac{\log d}{\log\log d}
$$

against $d/2$ for the symplectic point-to-line graph when $d-1$ is a prime power. Lean covers the numbered finite statements. The [scope report](docs/REPORT.md) distinguishes the graph interpretation, the exact profiles and the asymptotic estimates. See the [credits](CREDITS.md) for provenance.

## Reproduction

Use the [pinned toolchain](lean/lean-toolchain), [dependencies](lean/lake-manifest.json) and Python 3.11 or later with the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/lifts.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From the package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports with Lean, Nanoda and verified Con-Ron.
