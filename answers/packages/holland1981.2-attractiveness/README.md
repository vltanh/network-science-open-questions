# When does the chi-square approximation hold for receiver effects in a directed network?

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof coverage](docs/alignment.md) · [Comparator](lean/palomar/ReceiverTest/comparator.json) · [Credits](CREDITS.md)

[Holland and Leinhardt](../../../questions/holland1981.2.json) ask how to calibrate the likelihood ratio test for equal attractiveness in a directed network when both models fit sender effects and reciprocity. The statistic uses suprema to cover empty margins.

For mutually comparable sender odds bounded above and bounded log reciprocity, the $\chi^2_{n-1}$ approximation holds in Kolmogorov distance exactly when the expected mean out-degree grows faster than $\sqrt n$. If that mean divided by $\sqrt n$ tends to $a\in(0,\infty)$, the limiting displacement is $1/(6\sqrt2\,a)$ in chi-square standard deviations.

Write $d$ for the sum of the sender odds. Centering and scaling by Poisson deviance moments gives a normal limit precisely when $nd\to\infty$. Replacing $d$ by the observed mean degree requires a variance adjustment and $nd^2\to\infty$. At the lower boundary of this approximation receivers with two incoming arcs give a Poisson fluctuation, and the optimized network likelihood contributes an additive constant. The paper gives the limiting law for bounded expected total count as well.

Lean proves deterministic comparisons, including likelihood bounds at positive parameters through the explicit loopless margin law, the unique crossing of the Poisson mean, explicit error bounds for its bias and derivative, and the normal comparison with stated approximation errors. Passage to likelihood suprema, the stochastic estimates and the limit laws are manuscript arguments. The threshold does not classify unbounded log reciprocity or arbitrary mixtures of sender scales. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/receiver.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/receiver.py) test projections, information and margin identities in rational arithmetic. They compare Poisson fits with column deviances and check moment bounds, sparse trial laws and the limiting corrections on directed matchings. The likelihood calculations use decimal arithmetic.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
