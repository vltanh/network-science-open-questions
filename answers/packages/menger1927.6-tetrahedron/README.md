# Embedding in the tetrahedral curve

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/Tetrix/Challenge.lean) · [Comparator](lean/palomar/Tetrix/comparator.json)

[Menger’s question](../../../questions/menger1927.6.json) asks which curves occur in the spatial analogue of the Sierpiński triangle. The target is the intersection obtained by retaining four closed corner tetrahedra at every step. [Theorem 8](docs/paper.pdf#page=3) gives an exact criterion for any compact metric space. One choice of scale bounds must let every finite sample pass a coloring test through every finite range of scales. The test compares distances in the sample with nearness of finite words over a four-letter alphabet.

[Theorem 10](docs/paper.pdf#page=3) bounds the size of a square array of intersections of subcontinua. Splitting the crossings of a planar grid yields a graph of maximum degree three that cannot embed. The [finite graph test](docs/paper.pdf#page=4) decides the question for any finite simple graph by seeking a subdivision in a specific finite skeleton. In particular $K_5$ embeds and $K_6$ does not. A [local dendrite](docs/paper.pdf#page=7) embeds exactly when its core passes this test and every local valence is at most six.

Lean covers the numbered results, including the general criterion, the obstruction by subcontinua and a uniform limit lemma. The finite graph algorithm, the examples and the application to local dendrites are manuscript arguments. The [scope notes](docs/alignment.md) give the precise correspondence.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts require Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/verify.py) test dyadic cell geometry, the record count, the split grid, a drawing of $K_5$ and the routing obstruction for $K_6$. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

The [archive](submission.zip) contains the standalone Lean project. Extract it into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
