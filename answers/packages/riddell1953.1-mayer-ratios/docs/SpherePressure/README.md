# High-activity pressure and the order of limits for hard spheres

[Hexagon Math](https://hexagonmath.org/abs/2612.12544v1) · [Paper](paper.pdf) · [TeX](paper.tex) · [Statement guide](REPORT.md) · [Lean archive](formalization.zip) · [Challenge](../../lean/palomar/SpherePressure/Challenge.lean) · [Solution](../../lean/palomar/SpherePressure/Solution.lean) · [Comparator](../../lean/palomar/SpherePressure/comparator.json)

## The question and the answer

Stillinger and Salsburg asked about interchanging compression and the thermodynamic limit. For the leading equilibrium pressure coefficient in three dimensions both orders give three in compatible periodic boxes. The proof includes the bulk pressure at interior densities. The Lean results use the geometric and ensemble estimates as hypotheses.

[Catalogue question](../../../../../questions/stillinger1969.1.json) · [Proof references](paper_routes.tsv) · [Credits](../../CREDITS.md)

The mathematical source is [Mayer ratios, partition zeros and close packing in repulsive gases](https://hexagonmath.org/pdf/2612.12373v2), Theorems AB and AC, Sections 30 to 34. See the [TeX and Lean sources for Hexagon 2612.12373v2](https://hexagonmath.org/src/2612.12373v2).

## Reproduction

Compile `paper.tex` with pdfLaTeX until the cross-references settle. Verify the [archive digest](formalization.zip.sha256) with `sha256sum -c formalization.zip.sha256`. Extract `formalization.zip` into a fresh directory and run the following commands in that directory.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SpherePressure/comparator.json
```

The [shared package](../../README.md) provides the finite checks, dependency audit and independent kernel replay.
