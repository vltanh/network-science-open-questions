# Unit realizations of even half-loops

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/HalfLoop/Challenge.lean) · [Comparator](lean/palomar/HalfLoop/comparator.json)

[Friedman's question](../../../questions/friedman2008.7.json) asks how to replace a half-loop of even length while preserving irreducible growth. Delete the half-loop, take two copies of the remaining graph and join the two copies of its vertex by a path of the prescribed length. A single double cover can handle all long half-loops at once.

For a replacement attached only at that vertex, the draft gives a sharp obstruction. For every even length $L\ge2$ there are arbitrarily large unit hosts with $M$ edges on which the minimum cost is $M+L$ new edges. Equality forces the two-copy construction up to rooted isomorphism and isolated vertices. In particular the replacement cannot depend only on $L$.

The Lean project checks the finite realization theorem using positive supervectors and estimates for the lower bound. The [report](docs/REPORT.md) distinguishes the formal claims from the graph arguments in the manuscript. See the [credits](CREDITS.md) for sources, review and tools.

## Reproduction

Use Python 3.11 or later with its standard library and the [Lean toolchain](lean/lean-toolchain) with its [pinned dependencies](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From the answer package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports using Lean, Nanoda and verified Con-Ron.
