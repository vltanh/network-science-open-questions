# Continued fractions for connected multigraphs

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/ExcessFraction/Challenge.lean) · [Comparator](lean/palomar/ExcessFraction/comparator.json)

The [question](../../../questions/janson1993.8.json) asks for continued fractions for random multigraph generating functions. For the connected series $C$ of [Janson, Knuth, Łuczak and Pittel](https://arxiv.org/abs/math/9310236), the draft gives

$$
 \partial_z[-tC(-t,-z/t)]=e^{-t/2} H_q(y),\qquad
 q=e^{-t},\quad y=z e^{-t/2}(1-q)/t,\quad t>0.
$$

Taylor expansion of the deformed exponential gives a positive branched fraction for $H_q$. Its finite rational approximation of height $N$ has error at most $e/(N+2)$ on $|y|\le1/e$. At the critical tree limit $q=1$, $y=1/e$ the error is at least $e/(N+3)$. An integral recurrence gives an ordinary Stieltjes fraction of the same approximation order. For $0<z<1/e$ the common value after multiplication by $e^{-t/2}$ equals the Borel integral of the divergent excess expansion.

Lean proves the quotient and truncation identities under the stated hypotheses, the sharp discrete critical bounds, a finite moment comparison and a factorial estimate. The spectral construction, extension to the full disk, scalar lower bound and Borel integral are manuscript arguments.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [checks](checks/verify.py) compare exact multigraph coefficients, inversion polynomials, series division, walks, integral cuts and scalar fractions. Decimal evaluations test critical errors and the deformed exponential quotient. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
