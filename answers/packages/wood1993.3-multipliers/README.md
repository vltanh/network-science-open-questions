# Budget multipliers for path inequalities in network interdiction

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/CutPrice/comparator.json) · [Credits](CREDITS.md)

[Wood’s question](../../../questions/wood1993.3.json) concerns the weight of the budget row when interdicting different arcs has different costs. For each given path use the least cost of breaking an arc on it. Sort these costs, buy the longest affordable prefix and use the reciprocal of the next cost as budget multiplier. If all fit, take zero. Each arc row on a path gets weight at most one, equal to the smaller of one and the budget multiplier times that path’s least cost.

On a fixed support, balanced weights can redistribute at shared vertices. The [Royset and Wood relaxation](https://doi.org/10.1287/ijoc.1060.0191) with unit capacities gives the corresponding multiplier through a flow linear program. For exact residual count $K>0$, minimum cut size $K+u$ and integer budget $R$, the draft gives the sharp lower bound $K^2/(K+R-u)$ before rounding. It treats strength on a fixed support. Searching over supports is a different separation question. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/prices.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [reference code](checks/prices.py) takes lists of costs or families of such lists. `path_price` returns the prefix multiplier and residual count. `support_price` solves a supplied cut family by intersecting affine bounds with rational arithmetic. For each deletion size, the cheapest deletion gives the lowest such bound at every nonnegative multiplier. This implementation enumerates crossings of these bounds for small examples. The linear program in Section 3 avoids explicit cut enumeration for larger networks. The tests include ties, zero budget, affordable paths, all cuts of small extremal networks and a case where reciprocals of arc costs miss the best rounded value.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
