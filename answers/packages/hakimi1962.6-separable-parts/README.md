# Block counts for prescribed multigraph degrees

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/SeparableParts/Challenge.lean) · [Comparator](lean/palomar/SeparableParts/comparator.json)

[Hakimi](../../../questions/hakimi1962.6.json) asks which realizations of a degree list have the most and fewest separable parts. A block is one of the pieces left after splitting connected components at cut vertices. A single bridge counts once, as does a block consisting of a bundle of parallel edges. Vertices are labelled, loops are forbidden and the original problem allows disconnected realizations.

## Attainable counts

Write $2m$ for the sum of the positive degrees, $D$ for their maximum, $\ell$ for the number of ones and $g$ for the greatest common divisor of all degrees. Assume $D\le m$. The [unrestricted counts](docs/paper.pdf#page=1) form an interval. Its lower endpoint is

$$
L=\max\left\{n-1-m+D,\ \lceil\ell/2\rceil+[n-\ell\ge2]\right\}.
$$

The following table gives its upper endpoint. Use the first applicable row and put $S=2m/g$.

| Condition | Maximum |
| --- | --- |
| $m<n-1$ | $m$ |
| $S\ge2n-2$ and a sublist sums to $m$ | $n-1$ |
| $S\ge2n-4$ | $n-2$ |
| $g=2$ | $\lfloor S/2\rfloor$ |
| Otherwise | $n-3$ |

The [lower equality tests](docs/paper.pdf#page=5) and [upper equality tests](docs/paper.pdf#page=29) describe the extremizers. Direct [tests below the rank bound](docs/paper.pdf#page=16) avoid the partition problem. [Attaining the rank bound](docs/paper.pdf#page=28) is NP-complete even for distinct, pairwise coprime odd degrees with ratio at most $1+2^{-n^p}$ for each fixed positive integer $p$. In these instances every smaller positive count can be promised attainable even with connectedness.

## Connected realizations

The [connected extrema](docs/paper.pdf#page=2) apply when $m\ge n-1$. The [triangle criterion](docs/paper.pdf#page=9) and [lower-count exclusions](docs/paper.pdf#page=19) give the exact spectrum. Gaps are isolated but can occur at every even count. For example, take four twos and two sixes. The unrestricted counts are one through five, while the connected counts are one, three and five.

A [frequency criterion](docs/paper.pdf#page=26) tests when every degree list with specified frequencies has an interval of connected counts, provided a connected realization exists. Sort those frequencies $h_1\ge\cdots\ge h_k>0$. For $n\ge5$ the criterion is $\sum_{i=1}^k i h_i\ge2n-1$ or $k=1$ and $n$ odd.

## Construction and verification

The [Python module](checks/blocks.py) uses binary multiplicities. Its functions `minimum`, `maximum`, `possible`, `spectrum` and `realize` accept the option `connected=True`. The subset-sum step at $n-1$ is pseudopolynomial and can be expensive for large binary degrees. From the package root, try

~~~sh
(cd checks && python3 -B - <<'PY'
from blocks import realize, spectrum, inspect
d = [2, 6, 2, 2, 6, 2]
print(spectrum(d), spectrum(d, connected=True))
edges = realize(d, 3, connected=True)
print(edges, inspect(len(d), edges))
PY
)
~~~

Use Python 3.11 or later and the pinned [Lean toolchain](lean/lean-toolchain).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [archive](submission.zip) contains the Lean project at its root. Extract it into an empty directory. [Solution](lean/palomar/SeparableParts/Solution.lean) imports the proof library independently of the Challenge placeholders. [Replay](checks/replay.py) assumes a trusted build, audits axiom use and compares fresh exports with Lean, Nanoda and verified Con-Ron. See [credits](CREDITS.md) for roles.
