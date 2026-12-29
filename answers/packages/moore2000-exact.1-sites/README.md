# Site cluster sizes in small worlds and a uniform finite-ring estimate

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/SiteClusters/comparator.json) · [Credits](CREDITS.md)

[Moore and Newman](../../../questions/moore2000-exact.1.json) ask for the coefficient of each order in the site percolation generating function. Equation (2) gives a finite sum over the number of local clusters in the component of a random site. Its size is zero if the site is vacant. Above the transition the limiting probabilities can sum to less than one.

Equation (3) covers finite rings with an independent shortcut count and independent uniform pairs. The exact distribution depends on the count law. For fixed positive shortcut density and occupation probability strictly between zero and one, equation (4) bounds the relative error of the large-ring formula through sizes $o(\sqrt L)$ under fixed, binomial or Poisson counts.

## Computation

Use [checks/sites.py](checks/sites.py) from the checks directory. The arguments of `law` are the range, occupation probability, shortcut rate per local edge, largest size and decimal precision. The function `factors` returns the exact rational factors before the exponential at each positive order. At order zero both functions return the vacancy probability.

~~~python
from fractions import Fraction as Q
from sites import law, ring
print(law(2, Q(1, 3), Q(1, 8), 4, 12))
assert ring(5, 1, Q(1, 2), lambda z: z**2)[1] == Q(531, 5000)
~~~

The finite sum `ring` takes the length, range, occupation probability and generating function for the shortcut count. It enumerates subsets and partitions, so it suits short rings. Use `distinct=True` to exclude loops. The checks compare exact coefficients with truncated series iteration and finite probabilities with direct enumeration of occupations and shortcut endpoints. A numerical singleton check examines the finite-size error under the count models in the manuscript.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/sites.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. The replay audits axioms and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron.
