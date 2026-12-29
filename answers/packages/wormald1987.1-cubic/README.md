# Exact uniform sampling of unlabelled cubic graphs at order one hundred

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sampler](checks/sampler.py) · [Counts](checks/counts.tsv) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/CubicOrbits/comparator.json) · [Credits](CREDITS.md)

[Wormald’s question](../../../questions/wormald1987.1.json) asks for practical exact sampling around order 100. The target consists of isomorphism classes of simple undirected cubic graphs, including disconnected graphs. Each draw returns one edge list representing the chosen class. The labels within that class follow the sampler’s permutation convention.

Each permutation cycle can meet at most one edge orbit coming from longer cycles. This allows the algorithm to process cycle lengths from long to short within each group having the same part coprime to six. Outstanding edge orbits are counted by destination length and degree cost. The table sums over all possible permutation types using exact integers. Its preprocessing cost is $\exp(O((1+\log n)^2))$ in time and space, with expected polynomial drawing time given random access.

## Sampling

Run from the package directory with Python 3.11 or later. The code uses only the standard library.

~~~sh
python3 -B checks/sampler.py 100 --samples 5
~~~

The first line gives the number of classes. Each further line gives edges as pairs `u:v` with vertices numbered from zero. The command takes even orders from four and shares one table within the process. For repeated programmatic use import `Table` and `Draw` from `sampler` in the `checks` directory.

~~~python
from sampler import Draw, Table

table = Table(100)
draw = Draw()
edges, auxiliary_cycle_lengths = table.sample(100, draw)
~~~

The exact law assumes independent fair bits. The default source is `SystemRandom`. Providing `--seed` requests a pseudorandom test sequence. The implementation targets moderate orders. Memory, time and the Python recursion limit constrain larger inputs.

## Verification

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py --full
python3 -B checks/verify.py --benchmark 100 --reps 10000 --seed 20261228
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The full check follows every sampler choice with exact rational weights through order eight and compares with independent labelled enumeration and explicit relabelling orbits. The default check omits exhaustive sampling paths at order eight. The benchmark prints the unrestricted and connected counts for comparison with [the table](checks/counts.tsv). It evaluates connected counts by inverse Euler transformation. The sampler itself covers the unrestricted classes.

In a fresh Linux process with CPython 3.14.10 on an AMD Ryzen 9 9955HX3D, setup through order 100 took 22.045 seconds. Drawing 10,000 seeded samples at order 100 took 3.974 seconds including checks of simplicity, degree and symmetry. Peak resident memory was 370,644 KiB. These measurements exclude printing graphs.

Lean checks the numbered identities. The graph recurrence, reconstruction, complexity and timings remain manuscript and implementation results. To replay [submission.zip](submission.zip), extract it into an empty directory, run `lake build` there and use `python3 -B checks/replay.py /path/to/extracted/project` here. The checks use Lean, Nanoda and verified Con-Ron.
