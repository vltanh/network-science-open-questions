# Near-perfect matchings in graphs with few vertex orbits and in cylinders

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof correspondence](docs/REPORT.md) · [Lean statements](lean/palomar/MatchingRatio/Challenge.lean) · [Comparator](lean/palomar/MatchingRatio/comparator.json)

[Jerrum and Sinclair, §7(ii)](../../../questions/jerrum1989.3.json) ask which natural classes have a polynomial ratio $R$ of near-perfect to perfect matching counts. This draft gives a partial answer. In particular the general three-dimensional box with fixed boundaries remains open.

## Symmetry

Write $N$ for the graph order, $m$ for its size and $K$ for an upper bound on edge weights, normalized to be at least one. Assume a perfect matching exists. Define the height of $v$ as the largest ratio of the weight after deleting $v$ and a partner to the original perfect matching weight.

* If there are at most $q$ vertex orbits, $R$ is polynomial in $N$ and $K$ at fixed $q$. A cover of the heights by intervals of polynomial multiplicative width suffices. With unit weights, the worst degree in $N$ is between $2^q$ and $O(q2^q)$ for $q\ge 2$. Cubic examples have exponential $R$ with $O(\log N)$ orbits.
* For bipartite graphs, $q$ orbits meeting one side give $R\le (N^2/2)(1+4mK)^{q-1}$. The product estimate of Theorem 2 uses the weight incident to each smaller height level. Layered cycles show that the degree $2q$ in $N$ and the power $q-1$ of $K$ are sharp.

## Fixed boundaries

For fixed connected bipartite $H$, the growth of $R(H\square P_L)$ in even height $L$ is linear, quadratic or exponential according as the color imbalance of $H$ is zero, one or greater than one.

Theorems 8 and 9 give polynomial bounds on rectangular grids of fixed dimension and even volume $N$ when any even side or the second longest side is $O(\log N)$. Removing sites changes the problem. A planar induced strip with every opposite-color pair ratio in $[1/16,1]$ can have an exponential ratio after taking its Cartesian product with $P_3$.

## Reproduction

From this directory with Python 3.11 or later and assertions enabled, run

```sh
sha256sum -c MANIFEST.sha256
for f in height cylinders cylinders_even cylinders_profile cylinders_static cylinders_odd;do python3 -B "checks/$f.py"; done
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

The [archive](submission.zip) contains the Lean project at its root. The separate statement file uses placeholders. The [solution](lean/palomar/MatchingRatio/Solution.lean) imports proofs from the library. The [report](docs/REPORT.md) distinguishes their scope from the manuscript arguments. The replay script uses a trusted local installation of the verification tools. Build the paper with repeated runs of `pdflatex -no-shell-escape paper.tex` in `docs`.

[Credits](CREDITS.md) give the sources and research roles.
