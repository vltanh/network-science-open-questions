# Mean and median at the spectral edge of regular graphs

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/EdgeMeans/Challenge.lean) · [Comparator](lean/palomar/EdgeMeans/comparator.json)

[Friedman’s question](../../../questions/friedman2008.9.json) asks from which side the mean and median of the second adjacency eigenvalue approach the tree bound.

For fixed degree $d\ge3$ this draft proposes expansions with negative leading corrections on the scale $n^{-2/3}$. It treats uniform simple regular graphs, pairings, and sums of independent permutations with an extra perfect matching for odd degree. A permutation may be required to be a uniform Hamilton cycle. The normalized absolute moments converge for $0<p<3/2$. A common fixed point of two independent permutations in degree four shows why the endpoint can fail.

The [preprint of Huang, McKenzie and Yau](https://arxiv.org/abs/2412.20263v2) gives the weak limit for simple graphs and thus the median. For the mean the draft compares moments of smoothed counts over an expanding range of thresholds, then controls the contribution of rare graphs. The proof uses the estimates in the [coupling argument of Landon and Yau](https://arxiv.org/abs/1712.03881) for a growing range of ranks. The [report](docs/REPORT.md) describes the scope of the Lean proofs and the [credits](CREDITS.md) record the review.

## Reproduction

Use Python 3.11 or later with the standard library, the [Lean toolchain](lean/lean-toolchain) and its [pinned dependencies](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/means.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports with Lean, Nanoda and verified Con-Ron.
