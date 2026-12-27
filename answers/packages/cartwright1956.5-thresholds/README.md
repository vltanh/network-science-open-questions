# What thresholding misses in weighted structural balance

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/BalanceThresholds/Challenge.lean) · [Comparator](lean/palomar/BalanceThresholds/comparator.json)

[Cartwright and Harary](../../../questions/cartwright1956.5.json) ask how to treat graded relations. The [published weighted frustration index](../../literature--cartwright1956.5--weighted-balance.json) minimizes the strength of ties inconsistent with a single division. Optimizing the division separately at each threshold of strength gives a lower bound when the minimum disagreement count is integrated over thresholds.

For a fixed unbalanced signing, the [worst ratio](docs/paper.pdf#page=9) over nonnegative strengths is the largest number of negative fundamental cycles through a common forest edge, with a floor of one. The maximum ranges over spanning forests. When positive strengths lie in $[1,R]$ and absent ties are allowed, take the smaller of this factor and $R$. The costs agree for every weighting precisely when [distinct negative cycles share no edge](docs/paper.pdf#page=14).

The [Lean proofs](lean/BalanceThresholds) follow the numbered proofs of the manuscript. The [report](docs/REPORT.md) explains the finite layer representation, the proof dependencies and the scope of the application arguments.

## A certificate for a given network

[Theorem 43](docs/paper.pdf#page=17) gives a lower bound from a fractional packing of negative cycles and an upper bound from a division. Both are computed in [thresholds.py](checks/thresholds.py). Each edge is a pair of vertex indices and a sign. The strengths are integers or fractions in edge order. Parallel edges retain their own indices. Zero denotes an absent relation.

From this directory, run the diamond example with Python 3.11 or later.

~~~sh
PYTHONPATH=checks python3 -B - <<'PY'
from thresholds import certify, verify

edges = [(0, 1, -1), (0, 2, 1), (1, 2, 1), (0, 3, 1), (1, 3, 1)]
weights = [2, 1, 1, 1, 1]
certificate = certify(4, edges, weights)
assert verify(4, edges, weights, certificate) == (1, 2)
print(certificate)
PY
~~~

The verifier checks the negative sign product, even incidences, layer membership and capacity constraints directly. It also computes the cost of the proposed division. The lower bound need not equal the exact integral.

## Reproduction

Use the [pinned toolchain](lean/lean-toolchain) and [dependency revisions](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Finite checks](checks/verify.py) exercise restriction witnesses, forest loads, cycle intersections, noncommuting gains and malformed certificates. The [Lean archive](submission.zip) contains the project rooted at `lean/`. The [replay script](checks/replay.py) audits the library and compares fresh exports with Lean, Nanoda and verified Con-Ron. See [credits](CREDITS.md) for sources and roles.
