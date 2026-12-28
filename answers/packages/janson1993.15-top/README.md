# A first correction to the top-line probability in a random multigraph process

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/TopLine/Challenge.lean) · [Comparator](lean/palomar/TopLine/comparator.json)

In the random multigraph process on $n$ vertices, the endpoints of each new edge are independent uniform vertices. Let $p_n$ be the probability that the process never has simultaneous components with more edges than vertices. The [question](../../../questions/janson1993.15.json) asks for control over the sum of the errors in [(29.9) of Janson, Knuth, Łuczak and Pittel](https://arxiv.org/abs/math/9310236). The draft bounds the absolute error sum by $O(n^{-1/3})$ and derives

$$
p_n=\frac{5\pi}{18}\left(1+\frac{(3/2)^{1/3}}{10\Gamma(2/3)}n^{-1/3}+o(n^{-1/3})\right).
$$

A recurrence at fixed excess controls ratios between adjacent stopping coefficients. Up to excess $n/4$ this bounds the accumulated deficiency of the kernel. Later, a step gaining one vertex can be charged to a kernel size that occurs at no other such step. The scaled error tails vanish, so fixed-excess corrections determine the constant. Monotonicity in $n$ is a [separate question](../../../questions/janson1993.14.json).

Lean proves the numbered statements, including the recurrence elimination, moment and error estimates, product correction and exchange of limits. The graph interpretation, application of the bounds to the generating functions, convergence to a gamma mixture and evaluation of the correction are manuscript arguments.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [checks](checks/verify.py) compare exact stopped probabilities obtained by tree substitution and by direct recursion on component sizes and cycle ranks. They verify the array recurrences, factorial moments and product correction in finite examples. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
