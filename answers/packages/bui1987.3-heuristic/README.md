# Matching imbalance and local repair in random cubic graph bisection

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Finite checks](checks/contract.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/CoarseCut/comparator.json) · [Credits](CREDITS.md)

[Bui et al.](../../../questions/bui1987.3.json) ask why local bisection heuristics work so well after contraction on sparse regular graphs. The journal article leaves the contraction distribution open. [Bui’s thesis](https://hdl.handle.net/1721.1/7582), Section 6.2, specifies a random maximal matching for contracted Kernighan–Lin.

## What the draft proves

Use uniform simple labelled cubic graphs on $2n$ vertices conditioned on minimum width $b=o(\sqrt n)$. Form a maximal matching in uniform edge order, leaving out one match if needed for parity. Retain parallel edges and give each quotient vertex unit weight for balance. The optimal quotient width divided by $\sqrt n$ converges in law to $5|Z|/8$ for $Z$ centered normal of variance $23/640$. Even an optimal quotient cut leaves substantial errors. Uniform random rebalancing doubles its leading error count. For a near optimum, a greedy or Kernighan–Lin pass recovers at least two fifths of the leading excess cut.

Exact recovery is proved separately for $b=o(\sqrt n/\log^2 n)$ using random frontier contractions, a random path correction and logarithmic restarts. This applies to greedy, Kernighan–Lin and a single-vertex annealing scheme with explicit cold parameters. For the exchange rules a uniform correction also works.

## Open part

The draft does not show that the quotient heuristic on the matching finds a near optimum or that fine exchanges repair every error. It leaves the experimental annealing schedule unresolved. The finite inequalities are formalized. Graph estimates, limiting laws, algorithmic behavior and recovery are manuscript arguments.

## Reproduction

Use Python 3.11 or later and the pinned Lean toolchain. Run in this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/contract.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The checks evaluate the tree covariance recurrence numerically, solve small quotient instances by enumeration, compare the correction means and exchange gains to direct calculations, and test the sharp boundary construction and annealing table.

To check the [archive](submission.zip), extract it into an empty directory, run `lake build` there and then run `python3 -B checks/replay.py /path/to/extracted/project` here. Replay uses Lean, Nanoda and verified Con-Ron.
