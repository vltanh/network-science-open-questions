# Certified generating functions for lattice percolation with uniform shortcuts

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/LatticeSeries/comparator.json) · [Credits](CREDITS.md)

The [higher-dimensional question](../../../questions/moore2000-exact.3.json) asks for the cluster generating function on a lattice with shortcuts. The representation here gives every coefficient by finite arithmetic and an exponential factor. It encloses the threshold, the giant fraction and the finite cluster law at fixed positive shortcut density. The ordinary lattice series is a convergent expansion in cluster size. An elementary formula for that series remains outside this answer.

## Computation

Use [animals.py](checks/animals.py) from the checks directory with rational inputs. This example uses independent site occupation on the square lattice, range one, with one shortcut per local edge on average. The dimension and range determine the degree $2dk$. The endpoint intensity before site tests is $\rho=2dk\phi$.

~~~python
from fractions import Fraction as Q
from animals import histogram, capped, threshold, giant, finite_law, multipliers

d, k, m, site = 2, 1, 12, True
degree = 2*d*k
rho = Q(4)
p = Q(1, 2)
rate = rho if site else rho*p
table = histogram(d, k, m, site)
a = capped(table, site, m, p)
print(threshold(table, site, m, degree, rho, 24))
print(giant(a, rate, 30))
v, error = finite_law(a, rate, 30, 30)
assert error <= Q(1, 1000)
~~~

For bonds set `site=False` and use a positive usable intensity $\rho p$ for the giant and finite law. The threshold calculation takes $\rho$ in both cases. The histogram depends on dimension, range, cap and model. Its cost grows exponentially with the cap. Use $m\rho>1$ for the threshold bracket.

`capped` returns local probabilities through size $m-1$ followed by the entire probability of reaching size $m$, including infinite clusters. The default `multipliers(a, rate)` gives the exact factors through degree $m-1$. Multiply the entry at $n$ by $\exp(-n\lambda(1-a_0))$. Larger requested orders describe the process that discards outcomes encountering any local size at least $m$.

`finite_law` returns rational componentwise lower bounds and a single upper bound on the total missing finite probability, including the unlisted tail. Increase the cap, order and precision to tighten that certificate. The checks compare the exploration histogram with independent support enumeration, verify the coefficient recurrence by direct substitution, bracket the line threshold and certify the square-lattice intervals in the manuscript.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/animals.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. The replay audits axioms and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron.
