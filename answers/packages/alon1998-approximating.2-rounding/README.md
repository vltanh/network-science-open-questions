# Gaussian rounding for the Lovász number at polylogarithmic independence

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Finite checks](checks/rounding.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/ThetaRatio/comparator.json) · [Credits](CREDITS.md)

For an $n$-vertex graph with $\alpha(G)\le(\log n)^c$, $c>1$ fixed, the draft bounds its Lovász number by

$$
\vartheta(G)\le \left(\frac{c-1}{3}+o(1)\right)\frac{n\log\log n}{\log n}.
$$

The ordinary Ramsey recurrence in the same argument gives coefficient $c-1$. The improvement comes from applying the sparse Ramsey theorem to a Gaussian sample of a vector coloring and iterating in vertex neighborhoods.

[Alon and Kahale's ratio problem](../../../questions/alon1998-approximating.2.json) remains open. The [sign cube construction](../alon1998-approximating.1-theta/docs/paper.pdf) gives a lower bound of order $n/(\log n)^3$. Attaining order $n/(\log n)^2$ would require $\alpha(G)$ of order $\log n$.

## Reproduction

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/rounding.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The Python checks enumerate small graphs, test the edge estimate over extreme sample laws and check recurrence bounds in exact arithmetic. The normal tail and threshold examples use floating point.

For a fresh build extract [the archive](submission.zip) into an empty directory, run `lake build` there and run `python3 -B checks/replay.py /path/to/extracted/project` here. Replay uses Lean, Nanoda and verified Con-Ron. The [formal comparison](docs/alignment.md) covers the finite estimates, the recurrence under its sampling hypotheses and the conditional transfer to bounded scores. Verification of the hypotheses for graphs remains a manuscript argument.
