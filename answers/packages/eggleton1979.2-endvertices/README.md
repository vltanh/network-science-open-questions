# Endvertices in infinite realization graphs

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/SwitchEnds/Challenge.lean) · [Comparator](lean/palomar/SwitchEnds/comparator.json)

[Eggleton and Holton](../../../questions/eggleton1979.2.json) ask when the switching graph of nonisomorphic pseudographs has an endvertex. Their [1980 abstract](https://link.springer.com/chapter/10.1007/BFb0088904#Abs1) reports a classification without stating the criterion.

Assume infinitely many terms of the degree sequence are at least two. The [draft](docs/paper.pdf) derives an exact condition for existence. Every positive degree that occurs must occur infinitely often, and this suffices. For example, with only twos the realization consisting entirely of loops has one neighbor. With just one leaf and otherwise twos, no realization has exactly one neighbor.

For an individual component, re-pair finitely many edges and examine the changes a switch can make to the counts of connected types. Ignore types occurring infinitely often. The test asks whether some such re-pairing allows exactly one nonzero change. The local check needs counts only up to two. For maximum degree two the paper lists the components explicitly.

The [formal scope](docs/alignment.md) covers reachability of pairings up to isomorphism and truncation for the rules on multiplicities. The graph interpretation and degree criteria are manuscript arguments.

## Reproduction

Use the [Lean toolchain](lean/lean-toolchain), [pinned dependencies](lean/lake-manifest.json) and Python 3.11 or later.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/endvertices.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [tests](checks/endvertices.py) enumerate finite pairings, check the projected switch rules against unlabelled graphs and test the observation bound, its sharpness for words and the cases of finite and infinite ray counts.

For a clean build extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. The [replay script](checks/replay.py) checks axioms and runs Lean, Nanoda and verified Con-Ron. See [CREDITS.md](CREDITS.md) for sources and review.
