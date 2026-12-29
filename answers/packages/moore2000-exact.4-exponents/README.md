# Critical site and bond clusters on lattices with uniformly sampled shortcuts

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/ShortcutLaw/comparator.json) · [Credits](CREDITS.md)

The [exponent question](../../../questions/moore2000-exact.4.json) concerns a uniform site, weighted by the size of its cluster. At fixed positive shortcut density the proposed answer is $\sigma=1$ for the mean and $\tau=3/2$ for the critical size probabilities. Cluster counts per site have exponent $5/2$. The giant fraction grows linearly at the transition.

Equation (2) gives the amplitude and cutoff rate uniformly close to the transition on either side. The rate vanishes quadratically. The calculation takes the torus size to infinity first. Equation (3) gives a sufficient range where the asymptotic holds with a growing size on the finite torus. The probabilities average over occupations and shortcut choices.

The range and dimension are fixed. Local edges join neighbors along the axes. Fixed, binomial or Poisson shortcut counts are independent of the uniform endpoint pairs. Rates that vanish with system size, rewiring and distance-dependent shortcuts are outside this result.

## Computation

From the checks directory use exact probabilities in [critical.py](checks/critical.py).

~~~python
from fractions import Fraction as Q
from critical import local, diagonal, implicit
weights = local(Q(1, 5), site=True, upto=6)
assert diagonal(weights, Q(2, 3)) == implicit(weights, Q(2, 3))
~~~

`local` enumerates square-lattice configurations to the requested order. The returned weights omit larger sizes. At order $n>0$ the coefficient checks remove the common factor $\exp(-n\lambda\Pr(X>0))$. The script compares formal substitution with a compound Poisson recurrence, tests finite singleton formulas, and compares the recurrence with the saddle estimate for bounded laws obtained by conditioning on the local size cap. These bounded examples illustrate the limit calculation. They do not locate the lattice threshold.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/critical.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. The replay audits axioms and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron.
