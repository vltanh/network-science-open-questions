# Cubic savings in diameter-three augmentation

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/DiameterThree/comparator.json) · [Credits](CREDITS.md)

[Alon, Gyárfás and Ruszinkó](../../../questions/alon2000.2.json) suggested a quadratic upper bound on how much an augmentation to diameter three can save relative to adding $n$ edges. The draft gives a counterexample and a matching cubic upper bound with leading coefficient one.

Take triples from an alphabet of size $q$ with edges changing one coordinate. The plane of fixed first coordinate dominates. Add a new centre adjacent to this plane and to every remaining vertex outside the core. The saving is $q^3-q^2+1$ regardless of the number of extra vertices.

Lean proves the finite bounds, including the quantified refutation. The connected version and the asymptotic application of the [degree-diameter preprint](https://arxiv.org/abs/2608.03965v1) are in the manuscript. Expert review remains open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/diameter.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The finite tests enumerate pairs of edge-disjoint graphs through order five and check the construction, including connected examples.

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the axioms and check the comparator using Lean, Nanoda and verified Con-Ron.
