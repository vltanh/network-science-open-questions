# Parity of reduced strongly connected multidigraphs

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/KernelParity/Challenge.lean) · [Comparator](lean/palomar/KernelParity/comparator.json)

The [question](../../../questions/janson1993.17.json) asks whether reduced strongly connected multidigraphs of each fixed positive excess have equal total weight at even and odd orders. A labelled graph of order $n$ with multiplicities $m_{ij}$ receives weight $1/(n!\prod_{i,j}m_{ij}!)$.

The [proposed proof](docs/paper.pdf#page=3) splits a vertex of indegree and outdegree at least two into a merge and a split. The merge has only one outgoing arc and the split has only one incoming arc. Contracting that arc reverses the operation. The new label can occupy any of $n+1$ positions. This cancels the change in the label factorial and gives the [parity identity](docs/paper.pdf#page=4).

The [kernel polynomial](docs/paper.pdf#page=4) factors by $1+u$. Its quotient gives strictly positive coefficients in the proposed expansion (29.17). Conditional on the core obtained by contracting all eligible arcs, the number of extra vertices has the binomial law with success probability one half and one trial per mixed vertex of the core.

Lean proves the signed sum, the factorization, strict positivity and the formula after kernel substitution. The interpretation of that substitution for general multidigraphs and the conditional law appear in the manuscript. See [formal statements and scope](docs/alignment.md).

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [exact checks](checks/verify.py) enumerate small labelled kernels, test expansion and contraction and compare the coefficients with the bivariate generating function of Dovgal and coauthors. They include singleton loop kernels, multiple return arcs and conditioning on each core. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
