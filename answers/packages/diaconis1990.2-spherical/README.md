# Spherical functions and times to stationarity on finite trees

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/TreeSpheres/comparator.json) · [Credits](CREDITS.md)

[Diaconis and Fill](../../../questions/diaconis1990.2.json) ask how their finite level spectrum relates to Sawyer's spherical functions. The draft derives the finite parameters by imposing the leaf equation on the normalized infinite recurrence. The root spectral measure integrates polynomials of degree at most $2d-1$ exactly against the infinite measure at depth $d$. The manuscript gives the first moment discrepancy.

The same boundary polynomial determines the generating function of the time to stationarity. The draft couples the laws across depths by independent passage increments. For fixed branching number $m>1$ and fixed holding probability in the monotone range, their entire tail from depth $d$ has total variation distance asymptotic to $m^{-d}$ from ordinary independent passage times. This is a coupling of distributions.

Lean checks the spherical and passage recurrences, boundary factorization, sharp return identities, transform ratios and comparison inequalities. The [correspondence](docs/alignment.md) identifies the spectral and probabilistic deductions in the manuscript.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. Run from this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/tree.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

To replay from the [archive](submission.zip), extract it into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. The replay compares Lean exports and runs Lean, Nanoda and verified Con-Ron.

The [transition checks](checks/tree.py) compare the formulas with direct rational evolution and linear systems. Spectral sums and the exponential tail estimate use floating point. The cases include the line, depth one and the boundary of the monotone range.
