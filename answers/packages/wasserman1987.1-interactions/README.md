# Thresholds for symmetric dyad interactions and recovery from centered scores

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/DyadScores/comparator.json) · [Credits](CREDITS.md)

[Wasserman and Anderson](../../../questions/wasserman1987.1.json) ask how to combine actors from pair interactions. For supplied scores, the high components are the finest allowed partition when they contain no low pair. For one binary observation per dyad the saturated model lacks a finite ordinary maximum likelihood estimate. The paper proposes a symmetric pseudocount convention and analyzes normalized scores.

In [the Python implementation](checks/scores.py), `thresholds` accepts a symmetric score matrix and cutoffs. For a binary table `x` with zero diagonal use `centered(x)` for the normalized smoothed scores. Under the ideal block model `invert` enumerates compatible partitions with entry errors strictly below one eighth. Without singletons `stable` permits errors strictly below one quarter. The separate procedure `sample` uses a conservative probability bound for independent edges, with a floating-point cutoff. Use rational entries for exact deterministic comparisons.
## Verification

Use Python 3.11 or later and the pinned Lean toolchain. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/scores.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. The replay audits axioms and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron.
