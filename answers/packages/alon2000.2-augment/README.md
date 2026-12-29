# A Moore bound for diameter-three augmentation

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/DiameterThree/comparator.json) · [Credits](CREDITS.md)

[Alon, Gyárfás and Ruszinkó](../../../questions/alon2000.2.json) suggested that reducing the diameter to at most three requires at least $n-O(D^2)$ new edges for a graph of order $n$ and maximum degree $D$.

The answer is **no**. Triples from an alphabet of size $q$ with edges changing one coordinate give a connected construction of actual degree $3(q-1)$. At every order at least $q^3$ it saves at least $q^3-(q-1)^2$ edges relative to $n$. For any real $C$, the quadratic inequality fails at every sufficiently large actual degree $D$ and every order $n\ge D^3$.

Write $S(n,D)$ for the maximum saving at degree bound $D$, and $M=D^3-D^2+D+1$. For $D\ge7$,

$$
S(n,D)\le\min(n,M),\qquad S(M+t,D)\le M-\frac{t}{t+4D}(D^2-16D)\quad(t>0).
$$

The saving is asymptotic to $\min(n,D^3)$ uniformly in $n\ge1$ as $D$ grows, even with connected starting graphs. The [formal proof](lean/DiameterThree/CoreLimit.lean) uses the [degree-diameter theorem](https://arxiv.org/abs/2608.03965v1). Its Lean proof is included under [LeanPool](lean/LeanPool/MooreBound/). Expert review remains open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/diameter.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The finite tests enumerate pairs of edge-disjoint graphs at small orders and test the product constructions with an auxiliary centre or a subdivided core edge.

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the axioms and check the comparator using Lean, Nanoda and verified Con-Ron.
