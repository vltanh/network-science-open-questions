# Moments of selective walks in the permutation model

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/SelectiveTrace/Challenge.lean) · [Comparator](lean/palomar/SelectiveTrace/comparator.json)

[Friedman’s question](../../../questions/friedman2008.12.json) concerns using the expected selective trace on the entire probability space. A selective walk is nonbacktracking and has no short interval whose visited graph has nonbacktracking radius at least $\sqrt{d-1}$.

For fixed even degree, cutting walks into blocks produces an even moment from the ordinary selective trace and a correction for failures across the cuts. Separate differences in the block lengths control the two terms. A first moment bound for walks discarded at the length of one block relates this statistic to adjacency. All expectations include graphs with tangles.

The [report](docs/REPORT.md) describes the finite identities and estimates proved in Lean. The expansion in the block lengths, graph interpretation and spectral conclusion are manuscript arguments. See the [credits](CREDITS.md) for sources, review and tools.

## Reproduction

Use Python 3.11 or later with its standard library and the [Lean toolchain](lean/lean-toolchain) with its [pinned dependencies](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From the answer package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports using Lean, Nanoda and verified Con-Ron.
