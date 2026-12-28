# Mixing on Rubik's cube by random slice turns

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/CubeWalk/Challenge.lean) · [Comparator](lean/palomar/CubeWalk/comparator.json)

The walk in [Aldous, Example 5.9](../../../questions/aldous1983-mixing.5.json) takes a uniformly random nonidentity power of a uniformly random layer turn. At total variation level $1/(2e)$ the draft gives

$$
24\le \tau_{\mathrm{mod\ rotations}}\le\tau_{\mathrm{laboratory}}\le500 .
$$

With only the outer face turns it gives $26\le\tau\le334$ and a spectral gap of at least $3/200$. The lower bounds count paths that reach a set of controlled size. The upper bounds use the [exact face spheres through radius 15](https://doi.org/10.1137/120867366), a bound on spectral multiplicity and a test of the remaining representation matrices.

Lean proves the numbered local and finite results. The cube interpretation and numerical applications are detailed in the [scope report](docs/REPORT.md). The exact mixing times remain open. See the [credits](CREDITS.md) for review and provenance.

## Reproduction

Use Python 3.11 or later, NumPy, a C++17 compiler on a 64-bit Linux system and the [pinned Lean toolchain](lean/lean-toolchain) with [Mathlib](lean/lake-manifest.json). The matrix calculation uses a shared library in an empty build directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/events.py
python3 -B checks/coordinates.py
python3 -B checks/profile.py
build_dir=$(mktemp -d -p "$HOME")
c++ -std=c++17 -O3 -fPIC -shared checks/gram.cpp -o "$build_dir/gram.so"
OPENBLAS_NUM_THREADS=2 python3 -B checks/blocks.py "$build_dir/gram.so"
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The numerical Cholesky routine supplies a candidate factor. Acceptance requires an integer residual bound, so the reported maximum may differ across machines. The spectral profile calculation uses rational arithmetic.

For a clean Lean check, extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit and compare fresh exports using Lean, Nanoda and verified Con-Ron.
