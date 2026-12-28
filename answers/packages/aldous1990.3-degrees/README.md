# An extremal degree law for uniform spanning trees

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/TreeDegrees/Challenge.lean) · [Comparator](lean/palomar/TreeDegrees/comparator.json)

In a finite connected simple graph let $v$ have degree $r\ge1$ and let its neighbors have average degree at most $r$. Write $1+D_v$ for the degree of $v$ in a uniform spanning tree. For every integer $k\ge0$,

$$
\Pr(D_v\le k)\le \Pr\bigl(\operatorname{Bin}(r-1,1/(r+1))\le k\bigr)
\le e^{2/(r+1)}\Pr\bigl(\operatorname{Poi}(1)\le k\bigr).
$$

The complete graph $K_{r+1}$ attains the first bound at every threshold. For regular graphs with $r$ tending to infinity, the second bound gives the inequality of [Aldous, Conjecture 13](https://doi.org/10.1137/0403039) even for a limit superior. This concerns a [prescribed vertex](../../../questions/aldous1990.3.json). The local limit of [Nachmias and Peres](https://doi.org/10.1007/s00440-021-01072-2) describes a uniformly chosen vertex.

The proof factors the generating polynomial after eliminating nonneighbors, bounds the sum of the factor parameters by a local degree sum, then balances the factors. Lean covers the numbered statements. The interpretation in terms of random trees and the passage to limits are manuscript arguments, as are uniqueness at equality, the exact additive Poisson error and the averaged total variation bound. See the [scope report](docs/REPORT.md) and [credits](CREDITS.md).

## Reproduction

Use the [pinned toolchain](lean/lean-toolchain), [dependencies](lean/lake-manifest.json) and Python 3.11 or later with its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/degrees.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [submission.zip](submission.zip) into an empty directory, run `lake build` there and pass the extracted root to `python3 -B checks/replay.py /path/to/extracted/project` from this package. The script audits the library and compares fresh exports with Lean, Nanoda and verified Con-Ron.
