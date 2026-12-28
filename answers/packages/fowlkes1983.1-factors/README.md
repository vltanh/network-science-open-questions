# Cut shape and leaf labels in the Fowlkes and Mallows score

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Comparator](lean/palomar/CutFactors/comparator.json)

At a given cut let $T$ count the ordered pairs together in both trees and let $P,Q$ count the ordered pairs together in each tree. The [question](../../../questions/fowlkes1983.1.json) asks how to separate cluster sizes and leaf labeling. With $D=\sqrt{PQ}$ the score factors as

$$B_k=(Z/D)(T/Z).$$

Here $Z$ depends only on the cluster sizes. The [algorithm](checks/factors.py) uses the smaller of the profile bound and a bound with superadditive integer weights. Both factors lie in the unit interval for nonzero pair totals. The first equals one exactly when the cluster size multisets agree. The second ranks leaf labelings at fixed cuts. Its maximum is in $[3/4,1]$ and can equal $3/4$. Computing the exact maximum over relabelings is strongly NP-hard even at almost uniform sizes.

## Use

From this directory with Python 3.11 or later, run

~~~python
from checks.factors import compare, curve

cut = compare("aabb", "cccd")
print(cut.factors())
for k, cut in curve(4, [(0, 1), (2, 3), (4, 5)], [(0, 1), (2, 4), (3, 5)]):
    print(k, cut.factors())
~~~

The return values are the squared cut shape factor and the labeling factor as exact fractions. The fixed-cut example gives $(8/27,3/4)$. For a dendrogram use leaf indices from zero and assign index $n+j$ to the parent in merge $j$ starting at $j=0$. Resolve ties before supplying the binary merge sequences.

## Checks

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
python3 -B checks/large.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Exact checks](checks/verify.py) use integer optimization on small margins, compare sparse merges with direct pair counts, and test cases of the hardness reduction. The [large input check](checks/large.py) takes an optional leaf count. For a fresh formal replay extract [the archive](submission.zip) into an empty directory, run `lake build` there and run `python3 -B checks/replay.py /path/to/extracted/project` here. The [replay](checks/replay.py) checks the allowed axioms and compares fresh exports with Lean, Nanoda and verified Con-Ron. See [credits](CREDITS.md) for attribution.
