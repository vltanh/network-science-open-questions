# The duration of a waiting game in the random multigraph process

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/ExcessClock/Challenge.lean) · [Comparator](lean/palomar/ExcessClock/comparator.json)

The [game](../../../questions/janson1993.2.json) stops when complex components coexist or the core ceases to be cubic after suppression of degree two vertices. Its expected duration is

$$
\frac n2 + 0.4376846\ldots\,n^{3/4}
+0.1076269\ldots\,n^{2/3}+o(n^{2/3}).
$$

The paper gives exact constants. The survival probabilities equal those obtained by testing an independent threshold for the excess and stopping no later than the first failure of cleanliness. The threshold's atom at infinity accounts for the late contribution. The finite thresholds give the critical term.

Lean proves the finite threshold decomposition and the transfer from explicit mean estimates to the expansion with a convergent series coefficient. The verification of the hypotheses in the random multigraph process and the evaluation of that series in closed form are manuscript arguments.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/verify.py) enumerate ordered endpoint histories on small vertex sets, prune cores, test the coefficient ratios by excess and compare exact expected stopping times. Rational series bounds test the closed form independently of floating point evaluations. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
