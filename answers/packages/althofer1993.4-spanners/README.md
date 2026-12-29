# Edge counts and weights of spanners in random graphs

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/ShortDetour/comparator.json) · [Credits](CREDITS.md)

[Problem 4](../../../questions/althofer1993.4.json) leaves the random graph model open. The draft treats independent random lengths on $G(n,p)$ and unit lengths. With $np\gg\log n$ and $F(x)\sim\alpha x$ near zero, the proposed leading edge count and weight for fixed stretch $t\ge1$ are $n\log n/(2t)$ and $(\log n)^2/(4\alpha pt^2)$. The manuscript gives second terms under a quantitative tail condition.

For unit lengths it gives the first savings from short cycles in the sparse regime and the threshold for retaining a vanishing fraction of edges. Exact critical and dense size bounds in general remain open. Lean checks the deterministic detour certificates and finite estimates. The asymptotic arguments are in the manuscript.

## Verification

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/detours.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For an archive replay extract [submission.zip](submission.zip) into an empty directory, run `lake build` there and use `python3 -B checks/replay.py /path/to/extracted/project` here. The comparison uses Lean, Nanoda and verified Con-Ron.
