# What unseeded relationships tell us in snowball sampling

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Python estimator](checks/sampling.py) · [Lean challenge](lean/palomar/SnowballReplay/Challenge.lean)

In [Goodman's experiment](../../../questions/goodman1961.1.json), select each person independently with probability $0<p<1$. Interview those selected and follow $s$ stages of nominations. Each person interviewed, including anyone in the final stage, names $k$ distinct others. A target is a group of $m=s+k$ people for which tracing from any member for $s$ steps reaches exactly that group.

## What to count

Find the strongly connected components of the interview graph. Retain the components of order $m$ whose nominations all stay inside. Their number $D$ counts the fully observed targets. Remove their members from the initial seed set and repeat the tracing on the recorded rows. Let $Z$ count the targets still observed in full. With $b=(1-p)^m$ and $a=1-b$, use

$$
\overline M = Z + (D-Z)/a.
$$

This is unbiased for the population count $M$. Its variance is $(M-\mathbb E Z)b/a$. If $U$ targets are observed without any internal seed, the variance saved over Goodman's estimator is $\mathbb E U/a$. The improvement is strict exactly when outsiders can collectively reach every member of some target in time. The calculation needs neither incoming lists nor the population size.

## Example

In this directed cycle, starting at either outsider alone misses a member. Starting at both covers the cycle. At $p=1/2$ the variance falls from $1/7$ to $3/28$.

```python
from fractions import Fraction
from checks.sampling import history_mean, replay

rows = {"x": ["a"], "y": ["b"], "a": ["b"], "b": ["c"], "c": ["a"]}
design = dict(s=2, k=1, p=Fraction(1, 2))
result = replay(rows, {"x", "y"}, **design)
assert result.seeded == 0
assert result.covered == result.estimate == 1
assert history_mean(rows, **design) == 1
```

The returned variance estimates are for the sampling design. Their values on a particular sample can differ from the actual variances. The function `history_mean` averages over the seed sets compatible with the unmarked interview file. It can take exponential time in the number of interviewees outside completed groups.

## Which records help

Adding $U$ alone to the simplified data leaves their minimum attainable unbiased variance unchanged. Replay distinguishes internally seeded groups that would have been visible without those seeds. [The count comparison](docs/paper.pdf#page=8) includes exceptional small populations. [The full-record analysis](docs/paper.pdf#page=14) gives the extra gain from averaging, a variance bound attained by tracing to closure and an obstruction to uniform optimality at any fixed finite horizon. These comparisons require unbiasedness across populations, with the empty-sample estimate normalized to zero unless stated otherwise.

## Verification

Run from this directory with Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/design.py
python3 checks/capacity.py
(cd lean && lake build)
python3 checks/replay.py
```

[Design checks](checks/design.py) enumerate seed sets, compare component detection with the target definition and verify the variance formulas, fixed-size sampling and closure examples with rational arithmetic. [Capacity checks](checks/capacity.py) build the extremal examples and compare the digit calculation with integer optimization.

[The archive](submission.zip) contains the Lean project at its root. [Solution](lean/palomar/SnowballReplay/Solution.lean) imports the proofs independently of the statement placeholders in Challenge. The [replay script](checks/replay.py) audits axioms on a trusted local build and runs [Comparator](lean/palomar/SnowballReplay/comparator.json) on fresh exports with Lean, Nanoda and verified Con-Ron. The [correspondence](docs/REPORT.md) distinguishes the formal results from the manuscript arguments. See [credits](CREDITS.md) for roles.
