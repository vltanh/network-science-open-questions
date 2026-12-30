# Why short cycles account for fluctuations of spanning structures

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Exact tests](checks/cycles.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/CycleVariance/comparator.json) · [Credits](CREDITS.md)

[Wormald's question](../../../questions/wormald1999.8.json) asks why conditioning on the counts of short cycles can remove almost all variance in a count of spanning structures. The classical method requires the second moment to match the prediction from these counts.

The draft derives that match for a nonnegative symmetric weight on the colours of the edges incident to a vertex. The condition is that every nonnegative unit maximizer of the associated homogeneous polynomial has strictly positive coordinates. It allows ties and a degenerate Hessian. For a pair of marked structures the dominant matrices have rank one. Integrating the remaining directions gives a determinant whose logarithm is exactly the cycle series. For fixed degree $d\ge3$ the mean residual variance after normalization by the squared mean and conditioning through length $L$ has limiting upper bound $O_{d,q}((d-1)^{-L}/L)$, where $q$ is the alphabet size.

This explains the effect for perfect matchings, $2$-factors and prescribed regular decompositions. For Hamilton cycles, contraction of the shared paths gives the correction from connectivity. The draft gives obstructions for a count with an external bisection and for Hamilton cycles when half the degrees are three and half four. The conclusions concern expected conditional variance. They impose no uniform estimate on rare values of the counts.

## Reproduction

~~~sh
python3 -B checks/cycles.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The Python standard library tests compare direct enumeration of pairings with polynomial integration using exact integers. They check the common path formula, conditional marking and the spectral series, using floating point only for the series tests.

The [formal comparison](docs/alignment.md) includes the propagation of equality, finite bounds, projection identities and infinite spectral and Poisson series. The main probabilistic argument and the extension to Hamilton cycles remain manuscript proofs. Expert review is open.

To verify the [archive](submission.zip), extract it into an empty directory, run `lake build` there and run `python3 -B checks/replay.py /path/to/extracted/project` here. Replay uses Lean, Nanoda and verified Con-Ron.
