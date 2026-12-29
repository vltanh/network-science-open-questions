# Bond cluster sizes on a line and a ring with arbitrary finite interaction range

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/BondClusters/comparator.json) · [Credits](CREDITS.md)

[Moore and Newman](../../../questions/moore2000-exact.2.json) ask for the cluster size distribution seen from a site. The finite sum in equation (1) enumerates internal gaps and partitions. The matrix in equation (2) adds one site at a time. The line formula applies exactly for ring lengths $L>\max(2k,kn)$. The draft gives the correction at $L=kn$ for $n\ge3$ and a formula for every simple ring, counting each unordered bond once.

For the range-two expression in the published equation (31), multiply the coefficient of order $n$ by $n$ to obtain the site probability. The distinction already affects isolated pairs, which have four possible partners for the marked site.

## Computation

Use [checks/bonds.py](checks/bonds.py) with a positive integer range and a rational probability. From the checks directory run the following in Python.

~~~python
from fractions import Fraction
from bonds import gaps, line, ring
p = Fraction(1, 3)
assert gaps(2, 4, p) == line(2, 4, p)[4] == ring(2, 4, p, 9)
~~~

The direct partition sum suits small sizes. The sparse transfer computes a prefix of site probabilities. The checks compare them, reproduce the range-two density identity, verify the wrap correction, and enumerate open edge configurations independently on short rings.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/bonds.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. The replay audits axioms and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron.
