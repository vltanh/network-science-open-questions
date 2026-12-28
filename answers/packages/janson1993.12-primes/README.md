# Prime factors in the tree component expansion

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/TreePrimes/Challenge.lean) · [Comparator](lean/palomar/TreePrimes/comparator.json)

The [question](../../../questions/janson1993.12.json) asks why so many small primes occur in the coefficients of the tree component expansion. The limiting function in (27.9′) of [The birth of the giant component](https://arxiv.org/abs/math/9310236) has the expansion $S(\alpha)\sim\sum_{n\ge1}s_n\alpha^{1-3n}$, with

$$
 s_n=\sum_{j=0}^{\lfloor n/2\rfloor}
 \frac{(-2/3)^j(4n-2j-3)!!}{2^n(n-2j)!\,j!}.
$$

This is a terminating Gauss sum. Its denominator is $2^{n+\nu_2(n!)}$. The numerator contains every prime from $5$ through $3n-2$. The exact common divisor of the scaled summands accounts for a proportion tending to one of the logarithm of the numerator.

Lean proves the finite formula and arithmetic statements, including the existence of a minimizing summand for each prime $p\ge5$. The passage from the graph integral to the finite sum and the asymptotic estimate for the remaining factor are manuscript arguments.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [exact checks](checks/verify.py) compare the finite sum with the differential equation in Section 27 of the source paper and an algebraic generating function. They verify common factors and the digit construction against individual summands. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
