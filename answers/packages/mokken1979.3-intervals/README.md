# The index pairs of Mokken's clans

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/ClanBounds/comparator.json) · [Credits](CREDITS.md)

[Mokken](../../../questions/mokken1979.3.json) asks about sets that are both maximal for an ambient distance bound $n$ and maximal for an induced distance bound $m$. The draft classifies the pairs of positive indices that occur. With an edge to the complement the precise possibilities are

$$m=n\qquad\text{or}\qquad n<m\le 2n-2.$$

The ambient and induced diameters must equal $n$ and $m$ respectively. A nonempty set without such an edge qualifies exactly when its induced diameter is at most $n$, for any $m\ge n$. The weak diameter bound follows [Mokken's equation (8)](https://doi.org/10.1007/bf00139635) and the convention in [Laan, Marx and Mokken, Section 3.2](https://arxiv.org/abs/1510.08662v5).

Lean proves the classification, the component case and the construction. In the extremal examples, private chains through vertices outside a Hamming graph shorten ambient distances. A potential rules out enlargements of the induced subgraph, including simultaneous additions. A further question is to determine the smallest graph that realizes a prescribed strict pair.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/clans.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

To replay independently, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. This audits axioms and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron.

The [finite tests](checks/clans.py) enumerate labelled simple graphs through order five with all supersets, exhibit the failure of single-vertex testing on a maximal ambient clique, and check the profile and endpoint inequalities on small integers.
