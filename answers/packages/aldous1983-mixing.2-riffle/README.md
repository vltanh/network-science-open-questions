# Logarithmic mixing for Markov riffles

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/MarkovRiffle/Challenge.lean) · [Comparator](lean/palomar/MarkovRiffle/comparator.json)

A symmetric Markov word with switching probability $\theta$ determines both the cut and the interleaving. For fixed $0<\theta,\varepsilon<1$ the draft gives

$$
\tau_n(\varepsilon)=\Theta_{\theta,\varepsilon}(\log n),\qquad
\liminf_{n\to\infty}\frac{\tau_n(\varepsilon)}{\log_2 n}
\ge\max\left\{\frac{1}{h(\theta)},\frac{1}{-\log_2(1-\theta)}\right\},
$$

where $h$ is binary entropy in bits. The initial bit is fair. The upper bound allows time and position dependent switch probabilities bounded away from zero and one.

[Aldous](../../../questions/aldous1983-mixing.2.json) asks whether the ratio converges to a constant independent of the precision. That question remains open for general $\theta$.

The argument controls the conditional distribution of a card by studying intervals in the order of unexposed cards and counting free positions within each physical radius. Lean covers the numbered finite estimates. Their application to the shuffle and the transfer to the whole permutation are in the manuscript. See the [scope report](docs/REPORT.md) and [credits](CREDITS.md).

## Reproduction

Use the [pinned toolchain](lean/lean-toolchain), [dependencies](lean/lake-manifest.json) and Python 3.11 or later with the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/riffles.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From the package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports with Lean, Nanoda and verified Con-Ron.
