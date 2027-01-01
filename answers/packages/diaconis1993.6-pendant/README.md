# A sharp comparison of discrete exclusion with a single walk

[Hexagon preprint](https://hexagonmath.org/abs/2701.00628v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00628v1) · [AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Pendant/comparator.json) · [Credits](CREDITS.md)

[Diaconis and Saloff-Coste](../../../questions/diaconis1993.6.json) asked whether a fixed positive multiple of the walk gap divided by the particle count bounds the discrete exclusion gap below. In their rule each directed edge out of an occupied site has the same proposal probability. Attaching a leaf to a large clique refutes the comparison at every filling above one particle.

Write $R$ for the ratio of $r$ times the exclusion gap to the walk gap. A bound on the ratio of the average to the minimum degree keeps $R$ bounded away from zero. This covers all trees. Among connected simple graphs of order $n$ with minimum degree at least $s$, the least $R$ is asymptotic to

$$
\frac{rs}{s+(r-1)(n-1)}
$$

uniformly for integers $1\le s<n$ and $2\le r<n$. Attach a vertex to $s$ sites of a clique of order $n-1$ for the matching upper bound.

The Lean proofs cover the transition operators, the spectral characterization, the counterexample, the mean-degree comparison and the uniform asymptotic. They include the unit-rate identity for exclusion on weighted graphs.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/degree.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite tests](checks/degree.py) enumerate connected simple graphs through order five and test clique attachments through order eight. They bracket the gap by fraction-free elimination with one function value pinned and check the degree bounds with directed rounding. They also test the cut with the full degree cost, the boundary averages, the contraction with signed or vanishing coordinates and the star inequality for weighted edges.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From here run `python3 -B checks/replay.py /path/to/extracted/project` for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
