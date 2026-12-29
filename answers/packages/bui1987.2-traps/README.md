# Local minima and biased starts in regular graph bisection

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Finite checks](checks/bias.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/BiasCut/comparator.json) · [Credits](CREDITS.md)

[Bui et al.](../../../questions/bui1987.2.json) ask whether local heuristics usually find a minimum bisection once the degree is large, and whether few local minima might explain such behavior. Use uniform simple labelled regular graphs of sufficiently large fixed degree $d$ on $2n$ vertices, conditioned on minimum bisection width $b=o(n^{1-1/\lceil d/2\rceil})$. Orient a candidate split to maximize its fraction of labels agreeing with the optimum. Its advantage is that fraction minus $1/2$.

## Local minima

The draft confines nonglobal exchange minima to advantage $O(d^{-1/2})$ with high probability. For even $n$ and fixed even $b$, a nonglobal exchange minimum at zero advantage exists with probability bounded below by a positive constant. In the same regime, the expected count of strict majority bisections orthogonal to a minimizing split has large-degree exponential rate about $0.19923$ per vertex. The typical count remains open.

## Search

A uniform bisection with advantage $C d^{-2/3}$ rounded up to an attainable value suffices with high probability for greedy and Kernighan–Lin, for sufficiently large absolute $C$. Every start at advantage at least $C_2 d^{-1/4}$ works with high probability for those exchange rules. From such a start, single-vertex annealing also succeeds with high probability with the quadratic energy and cooling parameters from [Bui’s thesis](https://hdl.handle.net/1721.1/7582) and a prescribed polynomial budget. The experimental stopping rule and success from an ordinary random start remain unresolved.

## Reproduction

Use Python 3.11 or later and the pinned Lean toolchain. Run in this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/bias.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The checks enumerate bisections before and after a degree-preserving switch, join compatible cuts at widths zero and two and test exchange gains, the gain drift along a pass, count inequalities, annealing increments and an exponential tilt of the binomial distribution. The numbered results are finite implications. The random graph estimates, switchings, entropy asymptotics, search dynamics and recovery statements are manuscript arguments.

To check the [archive](submission.zip), extract it into an empty directory, run `lake build` there and then run `python3 -B checks/replay.py /path/to/extracted/project` here. Replay uses Lean, Nanoda and verified Con-Ron.
