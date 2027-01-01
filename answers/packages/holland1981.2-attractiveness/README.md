# When does the chi-square approximation hold for receiver effects in a directed network?

[Hexagon preprint](https://hexagonmath.org/abs/2701.00621v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00621v1) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof coverage](docs/alignment.md) · [Comparator](lean/palomar/ReceiverTest/comparator.json) · [Credits](CREDITS.md)

[Holland and Leinhardt](../../../questions/holland1981.2.json) ask how to calibrate the likelihood ratio test for equal attractiveness in a directed network when both models fit sender effects and reciprocity. The statistic uses suprema to cover empty margins.

For mutually comparable sender odds bounded above and bounded log reciprocity, the $\chi^2_{n-1}$ approximation holds in Kolmogorov distance exactly when the expected mean out-degree grows faster than $\sqrt n$. If that mean divided by $\sqrt n$ tends to $a\in(0,\infty)$, the limiting displacement is $1/(6\sqrt2\,a)$ in chi-square standard deviations.

Write $d$ for the sum of the sender odds. Centering and scaling by Poisson deviance moments gives a normal limit precisely when $nd\to\infty$. Replacing $d$ by the observed mean degree gives a normal limit with the adjusted variance exactly when $nd^2\to\infty$. At the lower boundary of this approximation receivers with two incoming arcs give a Poisson fluctuation, and the optimized network likelihood contributes an additive constant. The paper gives the limiting law for bounded expected total count as well.

Lean proves the threshold equivalence and the critical and sparse limits from the graph model. See the [statement map](docs/alignment.md) for the definitions, hypotheses and auxiliary estimates. The argument for finite attainment, an integral identity for the bias and the interpretation of rejection probabilities are manuscript arguments. The threshold leaves open arbitrary mixtures of sender scales and unbounded log reciprocity. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/receiver.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/receiver.py) test projections, information and margin identities in rational arithmetic. They compare Poisson fits with column deviances and check moment bounds, sparse trial laws and the limiting corrections on directed matchings. They verify the conditional dyad probabilities and simultaneous redistribution away from forbidden positions, including the two orientations of each fixed mutual pair. Likelihood and variance calculations use decimal arithmetic.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
