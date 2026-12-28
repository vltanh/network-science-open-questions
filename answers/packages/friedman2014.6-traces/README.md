# Direct adjacency traces for random covers

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof scope](docs/REPORT.md) · [Challenge](lean/palomar/DirectTraces/Challenge.lean) · [Comparator](lean/palomar/DirectTraces/comparator.json)

[Friedman and Kohler's question](../../../questions/friedman2014.6.json) asks for a proof of the relativized Alon conjecture by modified adjacency traces. The draft proposes capped powers and a direct trace expansion for an arbitrary finite base. In the Broder–Shamir model this includes independent half-loop labels with zero or one fixed points according to parity.

For an $n$-sheeted cover of a fixed base $B$, the proposed bound on the probability of a new eigenvalue at distance at least $\epsilon$ from the universal spectrum is $C_B/(n\epsilon^6)$. The matrix version treats self-adjoint polynomials of permutations and matching involutions. The expansion for one parity uses spectral functions of the original adjacency matrix. A conditional average over neighboring sheet counts gives one expansion on the full sequence.

Lean checks the reciprocal interpolation and rational Taylor estimates, with supporting inequalities for the graph proof. The [report](docs/REPORT.md) identifies the manuscript arguments. [Credits](CREDITS.md) describe review and tools.

## Reproduction

Use Python 3.11 or later with its standard library and the [Lean toolchain](lean/lean-toolchain) with its [pinned dependencies](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean project build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From the answer package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports using Lean, Nanoda and verified Con-Ron.
