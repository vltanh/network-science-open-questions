# Disconnection in the cubic degree-restricted graph process

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/LateClique/comparator.json) · [Credits](CREDITS.md)

The [question](../../../questions/wormald1999.19.json) concerns the probability of disconnection given that the random $3$-process finishes cubic. For even $n$ the draft proposes

$$
\Pr(D_n\mid\mathcal R_n)\sim\frac C{(\log n)^8},\qquad 0<C<\infty.
$$

The logarithmic lower bound alone rules out the proposed inverse-square scale. It comes from reserving four vertices until all others have degree three. The full leading term allows interleaving the final edges of the large component with those of the clique. Equation (12) gives the recurrence for the constant in (13).

[Lean](docs/alignment.md) checks the deterministic clock, reservation, incidence, switching and recurrence estimates. The random graph argument, including the derivation of the lower bound from the process and the main equivalent, is in the manuscript.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/tail.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract the [archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [exact tests](checks/tail.py) compare the recurrence against direct enumeration, test the integrating factor and compute the joint probabilities of reservation and of cubic disconnection at order eight. The printed scaled tail values are finite evaluations. No numerical approximation to the limiting constant is needed.
