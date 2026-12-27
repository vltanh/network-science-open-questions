# Circuits in multigraphs with prescribed degrees

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/HakimiCircuits/Challenge.lean) · [Comparator](lean/palomar/HakimiCircuits/comparator.json)

[Hakimi](../../../questions/hakimi1962.3.json) asks which realizations of a positive degree list have the most and the fewest circuits. The graphs are loopless multigraphs. Edge copies are distinct, and two parallel edges form a circuit. Connectedness is optional.

## Both extrema

Let $D$ be the largest degree, $2m$ the degree sum and $s=m-D$. Delete a vertex of degree $D$. Only $s$ edges remain. For a fixed graph on the active positions away from the hub, the [correction to the sum of the hub digon counts](docs/paper.pdf#page=4) is affine in each assigned degree separately. A [common pool](docs/paper.pdf#page=53) of at most $2s+\sum_{k=1}^s\lfloor 2s/k\rfloor$ degree-list positions supplies both a minimizing and a maximizing assignment. For a fixed graph off the hub, $4s$ positions suffice. The rule reconstructs every optimizer by including score-preserving exchanges. It takes $2^{O(s\log(s+2))}$ time up to polynomial factors in the binary input length.

## The minimum

A forest suffices at $m<n$. For $m\ge n$ put $r=m-n+1$ and let $\beta$ be the larger of the number of leaves and half the number of odd degrees. The [minimum](docs/paper.pdf#page=7) is $r$ exactly if $m+\beta\le2(n-1)$. The minimizers then are connected cacti allowing digons. The [small-excess test](docs/paper.pdf#page=13) uses time $2^{O(k\log(k+2))}$ up to polynomial factors, with $k$ the excess over $r$. For any fixed maximum degree a [block construction](docs/paper.pdf#page=9) bounds the necessary cores and gives a fixed-parameter algorithm. These minimum rules also handle connected realizations when feasible.

## The maximum

The [rounded path inequality](docs/paper.pdf#page=21) forces long paths of balanced bundles in graphs with many circuits. At bounded degrees at least four and sufficiently large order, if the prescribed degrees admit a [balanced cyclic order](docs/paper.pdf#page=3) then exactly the balanced cycles maximize. A [general algorithm](docs/paper.pdf#page=31) is fixed-parameter tractable in $D$ and the number of degree-three vertices.

With a [fixed edge budget](docs/paper.pdf#page=36) and unrestricted order the proposed extremizer of [Arman and Tsaturian](https://doi.org/10.37236/8747) maximizes for every $m\ge9$. A single bundle ties it at nine and is the only extremizer for positive sizes below nine, up to isomorphism and isolated vertices. The [branch calculation](checks/budget.py) uses exact integer recurrences. An [independent large-size argument](docs/paper.pdf#page=48) classifies every graph reaching eight ninths of the largest integer product at sum $m$, from $m=9000$ on. It also gives all [second-place graphs](docs/paper.pdf#page=52) in that range.

## Computation

The [Python solver](checks/circuits.py) uses the unrestricted hub rule. It returns a count and a multiplicity matrix in sorted degree order. Computation can be exponential as the number of edges off the hub grows. The module includes a test for the minimum within one of cycle rank and a balanced cycle constructor.

~~~python
from checks.circuits import hub_extrema

(low, a), (high, b) = hub_extrema([1, 1, 2, 5, 7])
assert (low, high) == (7, 11)
~~~

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/budget.py
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [archive](submission.zip) contains the Lean project at its root. The [replay](checks/replay.py) audits the proofs and checks fresh exports with Lean, Nanoda and verified Con-Ron. The [report](docs/REPORT.md) separates the formal statements from the arguments in the research draft. See [credits](CREDITS.md) for sources and roles.
