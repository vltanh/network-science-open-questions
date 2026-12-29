# Directed cliques, clubs and clans with sharp diameter bounds

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/DirectedClan/comparator.json) · [Credits](CREDITS.md)

[Mokken](../../../questions/mokken1979.4.json) asks for a directed extension. A directed $n$-clique is maximal for an ambient bound of $n$ on distance between every ordered pair, using [Luce's directed paths](https://doi.org/10.1007/BF02289199). A directed $n$-club is maximal for the induced diameter bound. A directed $n$-clan belongs to both families. The draft allows all nonempty sizes and explains the convention requiring at least three members.

For a directed $n$-clique that is an $m$-club with $1\le n\le m$, let $a$ and $D$ be the actual ambient and induced diameters. In addition to $0\le a\le n$ and $a\le D\le m$, the exact restrictions when $a<D$ are

$$a\ge2,\qquad 2n<3a,\qquad m\le\min(D+a-2,3a-3).$$

A directed cycle on $D+1$ members with private shortcuts realizes every admissible profile at minimum core order. For ordinary $n$-clans, $D-a$ has sharp upper bound $\lfloor(n-1)/3\rfloor$. The manuscript discusses individual pair detours and strongly connected examples with clubs and no clans.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/directed.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. The replay audits axioms and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron.

The [finite checks](checks/directed.py) enumerate loopless digraphs through order four with every subset and strict superset. They compute distances and exact enlargement thresholds in cycle examples, including simultaneous additions of private paths. Larger examples use the fact that any strongly connected enlargement containing an interior vertex must contain the entire path.
