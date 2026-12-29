# Degree dependence in the comparison of discrete exclusion with a single walk

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Pendant/comparator.json) · [Credits](CREDITS.md)

[Diaconis and Saloff-Coste](../../../questions/diaconis1993.6.json) ask whether the exclusion gap is always at least a constant times the single-walk gap divided by the particle count. For their degree-biased rule a clique with one pendant edge violates this at every filling above one particle as the clique grows. The draft gives a positive comparison controlled by the ratio of minimum to average degree.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/degree.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The checks enumerate connected simple graphs through five vertices and test clique attachments through eight vertices. Integer elimination checks definiteness with one function value pinned. The average-degree test uses an upper bracket on the walk gap and rounds the square roots in the denominator down.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From here run `python3 -B checks/replay.py /path/to/extracted/project` for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
