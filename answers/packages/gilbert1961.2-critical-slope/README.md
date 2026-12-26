# The vertical tangent in Gilbert's random plane network

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/REPORT.md) · [Comparator](lean/palomar/CriticalSlope/comparator.json)

[Gilbert, Section 5](https://doi.org/10.1137/0109045) considers the survival probability $P(E)$ of a typical station at mean degree $E$. The draft gives

$$
\lim_{h\downarrow0}\frac{P(E_c+h)-P(E_c)}h=+\infty .
$$

The lower bound is $c h^{1/(1+2a)}$ for any $0<a<1/2$ giving critical vacant arm decay $C(r/s)^a$. It extends to planar Poisson discs of finite second moment. A critical occupied point arm bound $C s^{-b}$ with $0<b\le1/2$ gives the upper power $2b/(2-b)$ under a finite $(2+2b)$ moment. Neither bound requires an exact arm exponent.

The proof follows interfaces from random cuts on a torus. For large discs the cost of reading a mark is balanced by the effect of replacing a forced disc with a local occupied circuit. In a separate model, keeping the local edges and adding an arbitrarily sparse layer of uniform shortcuts gives a finite positive tangent at its own threshold.

The Lean development includes the decision inequality for measurable products, Poisson calculus and the integrated power argument from finite-window data. The crossing geometry and its application to the random plane network are proved in the manuscript. [Finite checks](checks/interfaces.py) compare query decisions with lifted winding, test circuit substitution and check the shortcut slope in a block model.

## Reproduce the checks

From this directory, with Python 3.11 or later and the Lean toolchain selected by [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/interfaces.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root. Extract it into an empty directory to build it separately. Lake uses the dependencies pinned in [the manifest](lean/lake-manifest.json). [Challenge](lean/palomar/CriticalSlope/Challenge.lean) contains the statement placeholders. [Solution](lean/palomar/CriticalSlope/Solution.lean) imports the proofs independently of Challenge.

[Replay](checks/replay.py) runs the axiom audit and compares fresh exports from the local build with Lean, Nanoda and verified Con-Ron. It assumes the local build is trusted. The audit includes private helpers and permits only `propext`, `Classical.choice` and `Quot.sound`. A kernel check concerns the formal statements. The [correspondence](docs/REPORT.md) explains how they relate to the mathematics.

See [credits](CREDITS.md) for research and verification roles.
