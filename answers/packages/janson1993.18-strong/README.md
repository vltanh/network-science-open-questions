# A recurrence for strongly connected cubic multidigraphs

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/StrongCubic/Challenge.lean) · [Comparator](lean/palomar/StrongCubic/comparator.json)

[Janson, Knuth, Łuczak and Pittel](../../../questions/janson1993.18.json) ask for a recurrence for $s_{r0}$, the leading coefficient in the generating function of strongly connected multidigraphs of positive excess $r$. The [proposed recurrence](docs/paper.pdf#page=1) starts at $F_0=1$. Write $s_r=s_{r0}$. For $r\ge1$ compute

$$
F_r=-\sum_{b=0}^{r-1}F_b T_{r-b,b},
\qquad
s_r=-F_r-\frac1r\sum_{k=1}^{r-1}k s_k F_{r-k},
$$

where $T_{j,b}=\frac{(2j)!}{4^j j!}[z^j](1-z)^{-2j-1}(1-2z)^{1-3b}$. A [recurrence for the multipliers](docs/paper.pdf#page=6) gives the coefficients through excess $n$ in $O(n^2)$ arithmetic operations with $O(n)$ stored numbers.

The [integer recurrences](docs/paper.pdf#page=5) count partial matchings of incoming slots to outgoing slots. For a balanced cubic graph every slot is matched. The strong pairing count at $r$ labels of each type is $4^r(r!)^2s_r$.

Lean proves the signed subset identities, the integer recurrences, the interpretation by strong slot bijections and the diagonal convolution. The conversion to generating functions and the accelerated calculation are manuscript arguments. See [formal statements and scope](docs/alignment.md).

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [arithmetic checks](checks/verify.py) enumerate small injections and compare the integer recurrences, the accelerated computation and the published bivariate coefficient formula. They include empty labels, impossible type counts, loops, repeated arcs and unused slots. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
