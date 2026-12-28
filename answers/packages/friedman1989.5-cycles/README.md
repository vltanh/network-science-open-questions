# Trace orders for independent Hamilton cycles

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof scope](docs/REPORT.md) · [Challenge](lean/palomar/CycleTrace/Challenge.lean) · [Comparator](lean/palomar/CycleTrace/comparator.json)

For the union of $d\ge2$ independent uniform full cycles, [Friedman's question](../../../questions/friedman1989.5.json) concerns the inverse-size expansion of expected reduced-word returns. Write $q=2d-1$.

* With polynomial length factors in the combined error, the estimate extends beyond order $d$ exactly for $d\le92$. The largest order is asymptotic to $(e/2)\sqrt q\log q$.
* The first individual coefficient failing the square-root error bound has index $\lfloor\sqrt q\rfloor$ for $d\ge3$ and index two for $d=2$. Conjugates of squares require a linear factor in the length at index zero.
* A finite search over labelled graphs determines the tail exponent of the nontrivial spectral radius away from the breakpoints. Smooth tests using signed polynomial combinations give Alon's bound from full traces. Direct even moments have a strictly larger optimum.

Lean verifies the conditional rate criterion, threshold arithmetic and supporting estimates. The [scope report](docs/REPORT.md) distinguishes the application to random graphs and the finite checks. See the [credits](CREDITS.md) for tools and review.

## Reproduction

Use the [pinned toolchain](lean/lean-toolchain), [dependencies](lean/lake-manifest.json) and Python 3.11 or later with the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/cycles.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean check extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports using Lean, Nanoda and verified Con-Ron.
