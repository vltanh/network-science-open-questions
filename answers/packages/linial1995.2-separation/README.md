# Separated covers of normed spaces and volumes of simplices

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/TieVolume/comparator.json) · [Credits](CREDITS.md)

[Linial, London and Rabinovich](../../../questions/linial1995.2.json) ask how far apart the pieces within each color can be in a cover of a normed space of dimension $d$ by $d+1$ colors. Write $2m$ for the required separation, with diameters at most one.

The draft proves $m=O(1/d)$ when a subspace of dimension proportional to $d$ is uniformly isomorphic to Euclidean space. This includes $\ell_p^d$ uniformly for $1\le p\le2$. The argument uses only a bound on how many pieces an open ball of radius $m$ can meet. Varying additive offsets of the distances to the pieces gives a volume comparison involving simplex determinants of the subspace and its dual.

In the cube norm, closed grids attain $m=1/(2d)$. The draft proves optimality when each coordinate can exclude a prescribed color after any choices of earlier coordinates and the first projections have the stipulated gaps. **The upper bound for arbitrary cube covers and the universal conjecture remain open.** The final section describes the determinant loss and a possible weighted estimate. Matching lower bounds in the Euclidean section setting are also unresolved here.

Lean checks the affine volume comparison, the coordinate exclusion arguments and the grid construction. Section 3 of the manuscript constructs the affine maps using a fixed point argument. Section 4 derives the Euclidean bounds. These applications are outside the Lean statements. Expert review is open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/offsets.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The integer checks test grid endpoints and exclusions, determinants of affine maps with a shear and permutation, and transverse distance ties for all orders of a discrete choice of offsets through dimension four. They compare the sum of simplex volumes with a full period and check coverage of sample points in dimensions one and two.

To replay from [the source archive](submission.zip), extract it into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this package to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
