# Invariant bond thresholds on Cayley graphs

[Hexagon Math](https://hexagonmath.org/abs/2612.12438v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formalization guide](docs/REPORT.md) · [Challenge](lean/palomar/FiberBound/Challenge.lean) · [Solution](lean/palomar/FiberBound/Solution.lean) · [Comparator](lean/palomar/FiberBound/comparator.json)

## The question and the answer

[Benjamini, Lyons, Peres and Schramm](../../../questions/benjamini1999.2.json) asked whether the sharp expected-degree threshold for invariant bond percolation on every nonamenable Cayley graph is $a=d-\iota_E$, the supremum of finite mean degrees. The answer is **no**. On a [cubic tree of decagons](lean/FiberBound/CubicWitness.lean) the sharp threshold is $b=12/5$, strictly below $a=27/11$. A gap is impossible at lower degree.

A dense finite set can use a short path in each outer decagon. In a partition those paths must share the decagon with other pieces. The resulting bound applies to all translation-invariant bond laws with only finite clusters. Periodic partitions approach it from below.

## Which expected degrees are possible?

On an infinite Cayley graph let $b$ denote the finite-cluster supremum and $\theta$ the probability that the root belongs to an infinite cluster. The [full interval](lean/FiberBound/Interval.lean) of possible expected degrees is

$$
[2\theta,(1-\theta)b+\theta d)\quad (0\le\theta<1),\qquad [2,d]\quad(\theta=1).
$$

The proof of the strict upper bound joins finite pieces while allowing at most one vertex from an infinite cluster in each piece. A separate random partition limits the cost of cutting the edges between these vertices.

## Comparison and computation

The triple $(d,a,b)$ adds under Cartesian products. Across nonamenable Cayley graphs the normalized pairs $(a/d,b/d)$ approximate the whole region $0\le x\le1$, $x/(2-x)\le y\le x$ uniformly at every sufficiently large degree. Shared random priorities give the lower curve. A finite selection problem on permutations gives examples approaching it. The infimum of $b/a$ is $1/2$ and the supremum of $(a-b)/d$ is $3-2\sqrt2$.

On virtually free groups, [rational linear programs](lean/FiberBound/VInvariant.lean) determine both thresholds. A [projection](lean/FiberBound/VMarginal.lean) describes the closure of finite pattern distributions. A generating-set family on the free group of rank two relates equality to integer tilings. The offsets $\{0,1,3\}$ give $a=6$ and [the exact value](lean/FiberBound/AxisExact.lean) $b=104/19$.

## Reproduction

Use Python 3.11 or later with assertions enabled, the pinned Lean toolchain and a system supporting bubblewrap. Run from this directory.

~~~sh
sha256sum -c MANIFEST.sha256
sha256sum -c submission.zip.sha256
python3 -B checks/challenge.py
python3 -B checks/virtual.py
python3 -B checks/fibers.py
python3 -B checks/axis.py
(cd lean && lake exe cache get && lake build)
(cd lean && lake env lean scripts/Audit.lean)
(cd lean && lake env lake comparator --config=palomar/FiberBound/comparator.json)
python3 -B checks/replay.py
~~~

The finite checks test decagon costs, potential inequalities, phase cuts, selection estimates, integer packings and periodic examples. The [replay script](checks/replay.py) compares dependencies and checks fresh exports of the trusted build using Lean, Nanoda and verified Con-Ron. To test [the Lean archive](submission.zip), extract it to an empty directory, build there and pass its path to the replay script from this directory.

For the PDF, run pdfLaTeX in [docs](docs) until the cross-references settle. See [credits](CREDITS.md) for sources and tool use.
