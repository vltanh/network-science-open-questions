# Cancellation in the kernel expansion for connected graphs

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/MarkedSkeleton/Challenge.lean) · [Comparator](lean/palomar/MarkedSkeleton/comparator.json)

The [question](../../../questions/janson1993.1.json) asks why poles of order up to $r+2$ cancel when connected graphs of excess $r>0$ are enumerated by their reduced multigraphs. Signed cycles of edge labels eliminate loops and repeated edges. A second grouping marks decorated vertices before pruning. Each resulting skeleton contributes at most a simple pole. Only the unmarked trees have a double pole.

The formalization covers the signed cancellations, the exact coefficient identity on a fixed support, the skeleton order bound and the denominator and degree calculation with arbitrary skeleton weights. The [scope notes](docs/alignment.md) identify the graph interpretations and simple pole calculation in the paper.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [exact checks](checks/verify.py) compare original and marked kernel expansions at excesses 1 to 3 with loop and factorial weights. Independent simple graph counts come from splitting off the component containing the first label. The checks include the reciprocal sign, the fixed support identity and the full principal part. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
