# Equitable cuts at vanishing separation and the cost of a failed certificate

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Equitable/comparator.json) · [Credits](CREDITS.md)

[Dyer and Frieze](https://doi.org/10.1016/0196-6774(89)90001-1) study uniform graphs on $2m$ vertices with some bisection crossing at most a fraction $1/2-\varepsilon$ of the edges. The draft proves an expected cubic bound for CUT and its proof procedures at vanishing separation.

Write $t_j=(m^{-1/3}\log m)^{1/j}$. The original overlap test with adjustable tolerance works for $\varepsilon\ge C t_8$. A single margin using the same counts works for $\varepsilon\ge C t_4$. For either test, at a sufficiently small fixed multiple of its scale, a rare failure forces exponential expected cost in $m^{2/3}\log m$ for the full second stage. The paper gives a polynomially vanishing range for the fixed tolerance as well.

These lower bounds concern the specified fallback. A [separate search based on spectral approximation and prefixes](../boppana1987.2-search/docs/paper.pdf) reaches $C\sqrt{\log m/m}$ with a subcubic expected bit bound. Lean checks the numbered finite statements in the CUT manuscript. The asymptotic estimates are manuscript proofs. Expert review remains open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/equitable.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The diagnostics check small binary rectangles and count admissible graphs and distinguished cuts by enumeration. They test certificate boundaries on disjoint cliques and compare the search to exhaustive minimization. A strict ranking inversion misses a unique minimum of width nine on a graph of order ten.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this package for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
