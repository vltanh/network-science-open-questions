# Induced triples and the space for counting triangles in a stream

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/TripleBits/comparator.json) · [Credits](CREDITS.md)

[Bar-Yossef, Kumar and Sivakumar](../../../questions/bar-yossef2002.2.json) ask for a space lower bound in terms of the numbers $T_i$ of triples inducing $i$ edges. Let $T_3>0$ and $(T_1+T_2+T_3)/T_3\le B$. On this class of graphs, a randomized single pass over the edges in arbitrary order needs $\Omega(\min\{n^2,B/\varepsilon^2\})$ bits for relative error $\varepsilon$ with success probability $0.99$. The draft treats $n\ge32$, $B\ge112$ and $0<\varepsilon\le1/4$.

The lower bound concerns worst-case space with a ratio promise. The hard family has fixed size, edge count and degree multiset. With the additional promise $m\ge n^2/128$, the sampling upper bound matches up to an additive $O(\log n)$ bits. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/queries.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/queries.py) enumerate induced triples in small streams, test the common degrees, counts and earliest-edge witnesses, and check the decoding, moments, Hamming weights, rounding and pairwise independence with exact arithmetic.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
