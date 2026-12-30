# When do repulsive gases admit a real symmetric matrix representation?

[Hexagon Math](https://hexagonmath.org/abs/2612.12542v1) · [Paper](paper.pdf) · [TeX](paper.tex) · [Statement guide](REPORT.md) · [Lean archive](formalization.zip) · [Challenge](../../lean/palomar/GapMatrices/Challenge.lean) · [Solution](../../lean/palomar/GapMatrices/Solution.lean) · [Comparator](../../lean/palomar/GapMatrices/comparator.json)

## The question and the answer

Can the density coefficients of a repulsive gas always be represented by powers of a real symmetric tridiagonal matrix? A hard core and a second forbidden shell on the line give a negative quadratic form. Monotone repulsion in the nearest-neighbour range admits a real matrix. Convex gap energy characterizes reality of the zeros in every external field.

[Catalogue question](../../../../../questions/rotman2009.1.json) · [Proof references](paper_routes.tsv) · [Credits](../../CREDITS.md)

The mathematical source is [Mayer ratios, partition zeros and close packing in repulsive gases](https://hexagonmath.org/pdf/2612.12373v2), Theorems I, O, V and X, Sections 11, 17, 24 and 26. See the [TeX and Lean sources for Hexagon 2612.12373v2](https://hexagonmath.org/src/2612.12373v2).

## Reproduction

Compile `paper.tex` with pdfLaTeX until the cross-references settle. Verify the [archive digest](formalization.zip.sha256) with `sha256sum -c formalization.zip.sha256`. Extract `formalization.zip` into a fresh directory and run the following commands in that directory.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GapMatrices/comparator.json
```

The [shared package](../../README.md) provides the finite checks, dependency audit and independent kernel replay.
