# Irreducible edge representations with the same product spectrum

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/EdgePoles/comparator.json) · [Credits](CREDITS.md)

[Hashimoto (5.19)](../../../questions/hashimoto1989.3.json) has a negative answer. On his Figure 9 graph, the complete bipartite graph $K_{3,3}$ with an edge removed, differences of stars on opposite sides give inequivalent characters $(2,-1)$ and $(-1,2)$. Both yield $1+2u$.

For any $d\ge2$ and any distinct negative rational numbers $-s_1,\ldots,-s_d$, a common positive integer dilation of that spectrum occurs on arbitrarily many inequivalent irreducible constituents of a single graph. The graph can have arbitrarily large minimum degree. Varying the poles of a diagonal matrix while holding the product eigenvalues fixed gives the parameters for the degrees and neighbor counts.

Lean verifies the counterexample on edge arrays, the matrix criteria and the conditional embedding. The [scope](docs/alignment.md) distinguishes the general graph construction and other manuscript arguments.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/stars.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract [the archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [tests](checks/stars.py) check the mixed characters, the signed lifts on explicit graphs and the characteristic polynomial by rational elimination and evaluation through dimension eight.
