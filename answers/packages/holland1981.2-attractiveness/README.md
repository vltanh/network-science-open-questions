# When does the chi-square approximation hold for receiver effects in a directed network?

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof coverage](docs/alignment.md) · [Comparator](lean/palomar/ReceiverTest/comparator.json) · [Credits](CREDITS.md)

[Holland and Leinhardt](../../../questions/holland1981.2.json) ask about testing equal attractiveness while estimating sender effects and reciprocity. The draft defines the statistic by likelihood suprema to include empty margins.

Suppose the sender odds are mutually comparable and bounded above and the log reciprocity parameter stays bounded. The proposed chi-square approximation with $n-1$ degrees of freedom is valid in Kolmogorov distance exactly when the expected mean out-degree grows faster than $\sqrt n$. If the sum of sender odds divided by $\sqrt n$ tends to $a>0$, the limiting displacement in chi-square standard deviations is $1/(6\sqrt 2\,a)$.

For mean degrees bounded below, the draft gives a normal calibration using the observed mean degree and moments of a Poisson deviance. Its variance accounts for fitting the mean. Arbitrarily mixed sender scales and diverging reciprocity are outside the classification.

## Verification

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/receiver.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) in an empty directory. Run `lake build` there and `python3 -B checks/replay.py /path/to/extracted/project` here. The replay audits axioms and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [finite checks](checks/receiver.py) verify dyad projections, profile information and expected quadratic gains using rational arithmetic. They compare the full-square Poisson fit with the deviance reduction on small tables including empty margins, certify rational bounds on logarithms and evaluate moments in decimal arithmetic. The [Lean statements](lean/palomar/ReceiverTest/Challenge.lean) cover the numbered finite results. The limiting laws and model-specific estimates are manuscript arguments.
