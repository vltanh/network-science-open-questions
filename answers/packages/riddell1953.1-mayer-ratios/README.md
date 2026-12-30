# Mayer ratios, partition zeros and close packing in repulsive gases

[Hexagon Math](https://hexagonmath.org/abs/2612.12373v2) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/MayerRatios/Challenge.lean) · [Solution](lean/palomar/MayerRatios/Solution.lean) · [Comparator](lean/palomar/MayerRatios/comparator.json)

## The question and the answer

[Riddell and Uhlenbeck](../../../questions/riddell1953.1.json) asked how the high orders of the pressure expansions of hard spheres behave and whether they can detect a transition. The expansion in activity has consecutive coefficient ratio

$$
-R_M\,\frac{b_{n+1}}{b_n}=1+O\!\left(\frac{\log n}{\sqrt n}\right).
$$

The estimate is uniform in dimension and the integrable repulsive interaction. The only singularity on the convergence circle is at negative activity. The density expansion is a different series. Its unconditional large-order behaviour in three dimensions and the existence of freezing remain open.

## How to read the paper

* Section 2 derives the ratio from connected graphs by cutting trees and varying local leaf choices. Sections 3 to 10 study the radius, critical pressure, boundary effects and the geometry of zeros.
* Sections 11 to 27 separate positivity of moment matrices, continuation of pressure and reality of partition zeros. Smooth bounded repulsions on the line can pass any prescribed finite list of shifted moment tests while failing eventually for every shift.
* Sections 28 and 29 optimize the radius under changes of the interaction. Sections 30 to 40 study close packing, the leading equation of state on compatible tori, boundary conditions and exact counts. Sections 41 to 43 treat conditional virial tests and local order.

The [formalization guide](docs/REPORT.md) gives the scope of each checked statement. The ratio starts with the signed graph integral. The high-activity implications require geometric estimates proved in the paper. The order-of-limits arguments on tori are in the paper.

## Reproduction

Use Python 3.11 or later. Lean and Mathlib are pinned by `lean/lean-toolchain` and `lean/lake-manifest.json`. Run from the package root.

```sh
python3 -B checks/challenge.py
(cd lean && lake exe cache get && lake build)
(cd lean && lake env lean scripts/Audit.lean)
(cd lean && lake env lake comparator --config=palomar/MayerRatios/comparator.json)
python3 -B checks/replay.py
```

The standard comparator uses bubblewrap. The replay script checks fresh exports of a trusted build using Lean, Nanoda and verified Con-Ron. The permitted axioms are propositional extensionality, classical choice and quotient soundness. The statement templates in Challenge are separate from the proofs in Solution.

The finite examples use the Python standard library. Keep assertions enabled.

```sh
python3 -B checks/trees.py
python3 -B checks/jacobi.py
python3 -B checks/projection.py
python3 -B checks/geometry.py
python3 -B checks/entropy.py
```

The checks cover rooted trees and local choices, moment witnesses, the interval example and its real-root count, contact stars and periodic cells, and rational bounds used in the entropy and conditional virial tests.

The [archive](submission.zip) contains the Lean project. Its [digest](submission.zip.sha256) and the [package manifest](MANIFEST.sha256) can be checked from this directory with `sha256sum -c submission.zip.sha256` and `sha256sum -c MANIFEST.sha256`. Compile `docs/paper.tex` with pdfLaTeX until the cross-references settle. See [credits](CREDITS.md) for sources and AI use.
