# Nonbipartite Ramanujan quotients with sparse shortest cycles

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/RamanujanQuotients/Challenge.lean) · [Comparator](lean/palomar/RamanujanQuotients/comparator.json)

[Friedman and Kohler’s question](../../../questions/friedman2014.1.json) concerns nonbipartite Ramanujan graphs obtained by taking quotients of relative expanders.

For a prime $p\equiv1\pmod4$, use primes $q\equiv1\pmod4$ with $p$ a quadratic nonresidue modulo $q$. The bipartite LPS graph covers the dipole of degree $p+1$. Its quotient by an explicit left translation has $q(q^2-1)/2$ vertices, the sheet number of that covering. For fixed $p$ and sufficiently large $q$ it is simple, connected, nonbipartite and Ramanujan. The manuscript gives the exact girth, counts shortest cycles and shows that the number of vertex orbits grows at least logarithmically.

The [report](docs/REPORT.md) describes the generic quotient and arithmetic results in Lean. The LPS specialization, three-square input and asymptotics are outside the formal proof. The degree restriction is essential to this construction. See the [credits](CREDITS.md) for sources and review.

## Reproduction

Use Python 3.11 or later with the standard library, the [Lean toolchain](lean/lean-toolchain) and its [pinned dependencies](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/quotients.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For an independent build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From this package, run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports with Lean, Nanoda and verified Con-Ron.
