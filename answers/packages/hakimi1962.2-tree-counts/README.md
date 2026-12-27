# Extremal spanning-tree counts for prescribed multigraph degrees

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/TreeCounts/Challenge.lean) · [Comparator](lean/palomar/TreeCounts/comparator.json)

[Hakimi](../../../questions/hakimi1962.2.json) asks which realizations of a degree list give the extreme numbers of trees. The [draft](docs/paper.pdf#page=1) takes trees to mean spanning trees. The vertices are labelled, loops are forbidden and parallel edges give distinct choices. A disconnected realization has count zero.

Write $2m$ for the sum of the positive degrees, $D$ for their maximum and $N=\binom n2$ for the number of vertex pairs. We assume $D\le m$. The running times below suppress factors polynomial in the binary input length.

## Maximum

If $m<n-1$ all realizations tie. When $D=m$ the list forces a star of parallel bundles. Otherwise the [real optimum](docs/paper.pdf#page=3) uses weights $x^*_{ij}=w_i w_j/W$ off the diagonal, with $W=\sum_i w_i$ and $d_i=w_i(1-w_i/W)$. Every integral maximizer satisfies

$$
\left|x_{ij}-x^*_{ij}\right|\le18N.
$$

A [family with two hubs](docs/paper.pdf#page=8) requires an error of order $n^2$ on a single pair. A [weighted error bound](docs/paper.pdf#page=7) gives a $2^{O(n^2)}$ search that lists all maximizers of positive count. The [threshold problem](docs/paper.pdf#page=15) is NP-complete even for polynomially bounded odd degrees of ratio at most $1+n^{-p}$ for each fixed positive integer $p$. A fully polynomial approximation scheme on this class would imply $\mathrm P=\mathrm{NP}$.

## Minimum

The [zero test](docs/paper.pdf#page=9) runs in polynomial bit time. When it fails, every minimizer has only vertex-disjoint triangles as support cycles. The [recurrence](docs/paper.pdf#page=12) splits off a branch or a triangle and retains tied choices. It takes $2^{O(n)}$ time. Restricting the active vertices gives polynomial time in $n,m-D+1$ and the input bit length. For an input of $b$ bits this yields $2^{O(\sqrt b)}$ time. Whether polynomial time suffices in the binary model remains open.

[Requiring connectedness](docs/paper.pdf#page=14) gives a different minimum when zero would otherwise be attainable. The draft gives an exact search by reserving a tree. Even [approximating this minimum](docs/paper.pdf#page=18) within a constant factor strictly between $1$ and $21/16$ is NP-hard for distinct polynomially bounded degrees of ratio at most $2+n^{-p}$.

## Verification

Use Python 3.11 or later and the pinned [Lean toolchain](lean/lean-toolchain). Run from the package root.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [Lean project](lean) proves the proximity theorem for Laplacian cofactors and the supporting estimates identified in the [report](docs/REPORT.md). The matrix-tree interpretation, graph deductions, algorithms and hardness proofs are manuscript arguments. The [finite checks](checks/verify.py) use exact arithmetic and the Python standard library.

The [archive](submission.zip) contains the Lean project at its root. Extract it into an empty directory. [Solution](lean/palomar/TreeCounts/Solution.lean) imports the proof library independently of the Challenge placeholders. [Replay](checks/replay.py) assumes a trusted build, audits axiom use and compares fresh exports with Lean, Nanoda and verified Con-Ron. See [credits](CREDITS.md) for roles.
