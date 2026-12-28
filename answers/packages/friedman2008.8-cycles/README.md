# Cycle indicators in selective trace expansions

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/CycleExpansion/Challenge.lean) · [Comparator](lean/palomar/CycleExpansion/comparator.json)

[Friedman’s question](../../../questions/friedman2008.8.json) asks about the selective trace when an indicator can detect cycles. The proof counts selected occurrences. Components which are cycles disjoint from the walk give a Poisson exponential. The number of remaining selections is bounded by a constant times one plus the graph order.

The proposed expansion holds for the joint generating function of occurrence counts times the selective trace, uniformly on compact sets of complex marking variables. Subtracting its value at zero from its value at one gives the indicator case. The window test in the question forbids supercritical tangles. The manuscript explains the effect of allowing additional forbidden labelled trees.

Lean proves the finite truncation bound, the factorial series identity, the gap for antitone growth rates, the recovery of the principal polynomial and supporting estimates. The [report](docs/REPORT.md) specifies the remaining manuscript arguments. The [credits](CREDITS.md) identify sources, review and tools.

## Reproduction

Use Python 3.11 or later with its standard library and the [Lean toolchain](lean/lean-toolchain) with its [pinned dependencies](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From the answer package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports using Lean, Nanoda and verified Con-Ron.
