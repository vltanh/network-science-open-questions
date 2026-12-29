# Exact graph bisection in polynomial expected time above a separation threshold

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Finite checks](checks/search.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/CutSearch/comparator.json) · [Credits](CREDITS.md)

[Boppana](../../../questions/boppana1987.2.json) asks for an algorithm that always finds a minimum bisection and takes polynomial expected time on uniform simple graphs with given order $n$, size $m$ and minimum width $b<m/2$. The draft gives a deterministic exact search. The search counts the prefixes it must expand by mapping each to a cut whose objective gap is small relative to its distance from an optimum.

## Range

Put $p=4(m-b)/(n(n-2))$, $q=4b/n^2$ and $L=\log n$. Expected bit cost including verification is polynomial when

$$
D=\frac n2\left(\sqrt{p(1-q)}-\sqrt{q(1-p)}\right)^2
\ge L+C\sqrt{L}\log(2L)
$$

for a sufficiently large absolute $C$. This covers Boppana’s spectral range. If $D\ge C'L$ for a sufficiently large constant, a fast initial certificate gives expected cost $O(n^{\log_2 7}\log^{O(1)}n)$. The general exact-width problem stays open at weaker separation.

For the [Dyer–Frieze question](../../../questions/dyer1989.2.json), choose uniformly among all graphs of given order with a bisection of width at most $(1/2-\varepsilon)$ times their size. The draft gives the fast bound for $\varepsilon\ge C''\sqrt{\log n/n}$ up to $1/2$.

## Reproduction

Use Python 3.11 or later and the pinned Lean toolchain. Run in this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/search.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The checks compare the search, its dynamic program and its certificate with brute force on small graphs. They use supplied decompositions and a row sum bound. They also test the tilted probability identities and the fixed-total comparison. The formal statements concern finite inequalities, the prefix injection and the diagonal certificate. The spectral algorithm, probability estimates and expected-time guarantees remain manuscript arguments.

To check the [archive](submission.zip), extract it into an empty directory, run `lake build` there and then run `python3 -B checks/replay.py /path/to/extracted/project` here. Replay uses Lean, Nanoda and verified Con-Ron.
