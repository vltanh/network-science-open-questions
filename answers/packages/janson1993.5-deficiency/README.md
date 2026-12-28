# The first crossing of a deficiency threshold in the random multigraph process

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/DeficiencyTime/Challenge.lean) · [Comparator](lean/palomar/DeficiencyTime/comparator.json)

The [question](../../../questions/janson1993.5.json) concerns the moment $\tau_d$ when the kernel deficiency $D$ first exceeds $d$. The exact law in equation (4) selects a kernel with weight proportional to its number of eligible edges times its compensation weight. The last edge splits a distinguished path into two sequences of rooted trees.

For fixed $d$, let $t=(2\tau_d-n)/n^{3/4}$. Then $2t^4/3$ has limiting gamma law of shape $d+1$ and rate one. The centered excess has an independent Gaussian limit. The chance of skipping a level satisfies

$$
 \mathbb P(D_{\tau_d}=d+2)\sim
 \frac{(2/3)^{3/4}\Gamma(d+5/4)}{2\,\Gamma(d+1)}n^{-1/4}.
$$

Conditionally on this jump the gamma shape is $d+5/4$. The paper gives the marked kernel law in both cases and a joint Poisson limit for the successive crossings.

Lean proves finite reversal and counting identities, limits under explicit assumptions on the static coefficients, a reciprocal tail bound and estimates for the thinning argument. The application to multigraphs and the probability limits are manuscript arguments.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/verify.py) compare the coefficient law to direct enumeration of ordered histories, check exact normalization and print scaled overshoot probabilities. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
