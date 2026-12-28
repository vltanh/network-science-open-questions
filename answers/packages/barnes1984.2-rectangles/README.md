# A short proof for rectangle-bounded Monge transportation

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/PrefixTransport/Challenge.lean) · [Comparator](lean/palomar/PrefixTransport/comparator.json)

[Barnes and Hoffman](https://doi.org/10.1016/B978-0-12-566780-7.50007-6) ask for a [short proof](../../../questions/barnes1984.2.json) of their grouped transportation rule. At each cell take the least remaining row supply, column demand and group rectangle capacity. In cumulative coordinates, this rule gives the largest possible prefix sums. The [corner descent](docs/paper.pdf#page=2) shows that the entries recovered from them are nonnegative.

For nonnegative balanced margins and regular caps the output is feasible if and only if its bottom-right prefix reaches the prescribed total. In that case it simultaneously maximizes every supermodular reward. [Large margins](docs/paper.pdf#page=3) give a converse test for cap regularity without a feasibility assumption.

The Lean proofs follow the manuscript. The [report](docs/REPORT.md) describes the indexing, finite tests and limits of the literature comparison. Optimality and cumulative dominance have precedents in the [1985](https://doi.org/10.1137/0606048) and [1993](https://doi.org/10.1007/BF01585166) literature. The claim concerns a short proof of the displayed grouped rule.

## Reproduction

Use the pinned [toolchain](lean/lean-toolchain) and [dependencies](lean/lake-manifest.json). The finite tests use Python 3.11 or later and the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/rectangles.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a fresh build, extract the [Lean archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the proofs and compare fresh exports using Lean, Nanoda and verified Con-Ron. See [CREDITS.md](CREDITS.md) for sources and review.
