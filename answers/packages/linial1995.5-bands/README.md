# Sharp bandwidth bounds for separated points in normed spaces

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Band/comparator.json) · [Credits](CREDITS.md)

The estimate in [Conjecture 8.4](../../../questions/linial1995.5.json) follows from published local density bounds and packing. The draft proposes a sharper result. For a set of $n$ points separated by at least one in a $d$-dimensional normed space, a single order bounds every pair of ranks at distance $L$ in the original space by a span of $O_d((1+L)n^{1-1/d})$.

Lean proves the finite estimates through the conditional ordering theorem. The proof that the geometric construction satisfies those hypotheses is in the manuscript. Expert review remains open.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/bins.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The exact checks cover translated windows, a finite sixth moment expansion, repeated tuple entries, private coefficients, rounding, telescoping bin paths and ranks. The small configurations test individual steps at several scales independent of the asymptotic choice of depth.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From here run `python3 -B checks/replay.py /path/to/extracted/project` for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
