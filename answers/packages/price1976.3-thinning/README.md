# Sampling Price’s cumulative advantage distribution

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/PriceSample/Challenge.lean) · [Comparator](lean/palomar/PriceSample/comparator.json)

[Price’s question](../../../questions/price1976.3.json) asks whether binomial sampling amounts to shifting $m$ in $B(n,m+2)$. Put $c=m+2$. If $y_j$ denotes the expected sampled frequency at score $j$, a common shift would make $D_j=j(y_j/y_{j+1}-1)$ constant. For every retention rate strictly between zero and one, [Corollary 9](docs/paper.pdf#page=5) excludes a common shift on infinite support and at every finite upper cutoff of at least three.

The result holds when a publication is retained and its citations are sampled. It holds as well when all successes are sampled and only positive counts recorded. The [sampling rule](docs/paper.pdf#page=2) applies to expected frequencies. The [marked-item identity](docs/paper.pdf#page=7) addresses size bias.

On infinite support the [local estimates](docs/paper.pdf#page=3) decrease strictly to the original argument. An [exact mixture](docs/paper.pdf#page=6) over integer shifts replaces a common shift. For a protected publication its probability weights are negative binomial. With a finite cutoff the estimates [turn at most once](docs/paper.pdf#page=4) and increase at the last step. The [last three frequencies](docs/paper.pdf#page=5) determine the original parameter and retention rate up to a common frequency scale.

Lean proves the numbered results using the beta recurrence. The integral argument for recovery on infinite support, normalization, other publication credits and the statistical interpretation are manuscript arguments. See [formal statements and scope](docs/alignment.md).

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts require Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [arithmetic checks](checks/verify.py) use rational frequencies and geometric remainders for the infinite sums. They exercise the boundary cases, size bias, the inversion polynomial, intermediate ties and mixture coefficients. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
