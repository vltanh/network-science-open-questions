# Repulsive gases and hard spheres

## Consecutive Mayer coefficient ratios for repulsive gases

[Hexagon Math](https://hexagonmath.org/abs/2612.12373v3) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement guide](docs/REPORT.md) · [Lean archive](docs/formalization.zip) · [Challenge](lean/palomar/MayerRatios/Challenge.lean) · [Solution](lean/palomar/MayerRatios/Solution.lean) · [Comparator](lean/palomar/MayerRatios/comparator.json) · [Question](../../../questions/riddell1953.1.json)

Riddell and Uhlenbeck asked about the large orders of the pressure expansions and a possible transition for hard spheres. For the activity coefficients the answer includes a uniform rate,

$$
-R_M\,\frac{b_{n+1}}{b_n}=1+O\left(\frac{\log n}{\sqrt n}\right).
$$

The only singularity on the convergence circle is at negative activity. The large-order asymptotics of the virial coefficients and the existence of freezing remain open for hard spheres in three dimensions.

## When do repulsive gases admit a real symmetric matrix representation?

[Hexagon Math](https://hexagonmath.org/abs/2612.12542v1) · [Paper](docs/GapMatrices/paper.pdf) · [TeX](docs/GapMatrices/paper.tex) · [Statement guide](docs/GapMatrices/REPORT.md) · [Lean archive](docs/GapMatrices/formalization.zip) · [Challenge](lean/palomar/GapMatrices/Challenge.lean) · [Solution](lean/palomar/GapMatrices/Solution.lean) · [Comparator](lean/palomar/GapMatrices/comparator.json) · [Question](../../../questions/rotman2009.1.json)

Can the density coefficients of a repulsive gas always be represented by powers of a real symmetric tridiagonal matrix? A hard core and a second forbidden shell on the line give a negative quadratic form. Monotone repulsion in the nearest-neighbour range admits a real matrix. Convex gap energy characterizes reality of the zeros in every external field.

## High-activity pressure and the order of limits for hard spheres

[Hexagon Math](https://hexagonmath.org/abs/2612.12544v1) · [Paper](docs/SpherePressure/paper.pdf) · [TeX](docs/SpherePressure/paper.tex) · [Statement guide](docs/SpherePressure/REPORT.md) · [Lean archive](docs/SpherePressure/formalization.zip) · [Challenge](lean/palomar/SpherePressure/Challenge.lean) · [Solution](lean/palomar/SpherePressure/Solution.lean) · [Comparator](lean/palomar/SpherePressure/comparator.json) · [Question](../../../questions/stillinger1969.1.json)

Stillinger and Salsburg asked about interchanging compression and the thermodynamic limit. For the leading equilibrium pressure coefficient in three dimensions both orders give three in compatible periodic boxes. The proof includes the bulk pressure at interior densities. The Lean results use the geometric and ensemble estimates as hypotheses.

## Sources and formalization

The papers share a Lean library. Each article links to its own statements, proofs and archive of imported modules. The [combined article, Hexagon 2612.12373v2](https://hexagonmath.org/pdf/2612.12373v2) includes further work on the activity radius, zeros, dense packings and conditional virial tests. Its [source archive](https://hexagonmath.org/src/2612.12373v2) contains the TeX and Lean files. The [formalization guide](https://github.com/vltanh/network-science-open-questions/blob/70b6f8d02f4da17415ea0d3dbe2ca73c300bc000/answers/packages/riddell1953.1-mayer-ratios/docs/REPORT.md) documents that scope. See [credits](CREDITS.md) for attribution and AI use.

## Reproduction

Use Python 3.11 or later with assertions enabled. Lean and Mathlib are pinned by `lean/lean-toolchain` and `lean/lake-manifest.json`. Run from the package root.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c submission.zip.sha256
python3 -B checks/focused.py
(cd lean && lake exe cache get && lake build)
(cd lean && lake env lean scripts/Audit.lean)
for project in MayerRatios GapMatrices SpherePressure
do
  (cd lean && lake env lake comparator --config="palomar/$project/comparator.json")
done
python3 -B checks/replay.py
```

The [library archive](submission.zip) contains the shared project. The article archives use the same statement and solution sources and retain the corresponding imports. The comparison script checks each file against its source. Compile each `paper.tex` with pdfLaTeX until the cross-references settle.

The comparator uses bubblewrap. The replay script uses fresh exports from a trusted build, Lean, Nanoda and verified Con-Ron. The permitted axioms are propositional extensionality, classical choice and quotient soundness. Only the statement templates contain placeholders.

## Finite checks

```sh
python3 -B checks/trees.py
python3 -B checks/jacobi.py
python3 -B checks/geometry.py
python3 -B checks/projection.py
python3 -B checks/entropy.py
```

The tree check covers connected graphs and local leaf choices. The matrix check uses independent moment recursions. The geometry check covers contact stars and periodic cells. The projection and entropy checks concern the interval example, lattice trace moments and conditional virial tests of the cited source.
