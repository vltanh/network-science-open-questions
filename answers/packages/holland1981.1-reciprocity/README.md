# The likelihood ratio for reciprocity with fitted sender and receiver effects

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Comparator](lean/palomar/DyadScore/comparator.json)

[Holland and Leinhardt](../../../questions/holland1981.1.json) ask about the null likelihood ratio for a common reciprocity effect in a directed network. The draft uses the difference of likelihood suprema so the test is defined even with empty rows.

The question has no universal chi-square answer. For arc probabilities comparable to $q$ and bounded away from one, let $d=nq$. For growing $d$ the proposed reference law is $(G-B/\sqrt I)^2$ with $G$ standard normal and $B,I$ as in the manuscript. The shift vanishes as $q$ tends to zero. Fixed dense examples can have arbitrarily large limiting noncentrality. A corrected score for $d\ge\log^5 n$ only needs the restricted fit.

For bounded $d$ the reference is the Poisson deviance for the mutual count. The mean in the original pilot scaling tends to $9/2$, giving a limiting probability of about $0.07819$ above the threshold $3.84$. These results cover comparable probabilities and their complements. Arbitrary sequences with mixed scales can require different asymptotics.

## Verification

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/reciprocity.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [the Lean archive](submission.zip) in an empty directory, run `lake build` there and `python3 -B checks/replay.py /path/to/extracted/project` here. The replay checks allowed axioms and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [finite checks](checks/reciprocity.py) use rational arithmetic for the score moments, the weighted projection and the replicated examples. High precision decimal arithmetic compares exact profile formulas on regular digraphs against the limiting deviance and evaluates the pilot cutoff. The [formal scope](docs/alignment.md) separates the finite Lean results from the distributional arguments in the manuscript. See [credits](CREDITS.md) for sources and review.
