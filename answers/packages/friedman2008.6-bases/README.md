# Exterior bases in the trace expansion for random permutations

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof scope](docs/REPORT.md) · [Challenge](lean/palomar/TraceBases/Challenge.lean) · [Comparator](lean/palomar/TraceBases/comparator.json)

[Friedman's question](../../../questions/friedman2008.6.json) concerns the coefficient $g_i(k)$ of $n^{-i}$ in the expected number of irreducible closed walks of length $k$ for $p$ independent uniform permutations. Put $q=2p-1$, $s=\sqrt q$, $L=\lfloor(s+1)/2\rfloor+1$ and $r=i+1$. Assume $p\ge2$.

* With error $O((1+k)^C s^k)$, the single base $q$ suffices precisely for $r<L$.
* A finite polynomial exponential sum suffices precisely for $r<L$ or for $r=L$ with nonsquare $q$. Section 5 gives the finite expansion, including an explicit degree-four example.
* At each other order infinitely many positive poles force distinct bases. The grouped expansion in Section 7 converges absolutely over finite blocks. The grouping matters even for real bases and bounded polynomial degrees.

Lean verifies the conditional pole obstruction and supporting estimates. The [scope report](docs/REPORT.md) identifies the graph and analytic arguments in the manuscript. See [credits](CREDITS.md) for review and tools.

## Reproduction

Use the [pinned toolchain](lean/lean-toolchain), [dependencies](lean/lake-manifest.json) and Python 3.11 or later with the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/bases.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean check extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports using Lean, Nanoda and verified Con-Ron.
