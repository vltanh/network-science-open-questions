# Flow refinement in regular graphs of prescribed bisection width

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Finite checks](checks/width.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/WideFlow/comparator.json) · [Credits](CREDITS.md)

[The larger-width question](../../../questions/bui1987.5.json) concerns the uniform distribution on simple labelled regular graphs with $2n$ vertices and minimum bisection width exactly $b$. Fix $d\ge3$ and set $r=\lceil d/2\rceil$. The draft gives a deterministic polynomial algorithm with the following guarantees, each with probability tending to one.

* For $1\le b\le c_dn$, the additive error is $O_d(n(b/n)^r/\log(n/b))$, where $c_d>0$ is sufficiently small. In particular the relative error vanishes throughout $b=o(n)$.
* For any fixed $M>0$, the algorithm can be set to attain the exact optimum through $M n^{1-1/r}(\log n)^{2/r}$. Width zero is handled by a component table.

A vector relaxation supplies a starting cut. A sequence of minimum cuts with finite terminal capacities bounds the movement and locates errors near the cut. The balance computation uses small connected components and a deterministic family of colourings. Section 2 bounds the probability cost of passing from a planted split to width conditioning, allowing graphs with several minimum bisections.

The algorithm needs neither $b$ nor the reference split. It has a large polynomial degree depending on $d$ and $M$. It does not certify optimality. For widths above $c_dn$ the bound $dn$ gives only a constant ratio. Vanishing relative error at linear width remains open.

## Reproducibility

From the package directory, with Python 3.11 or later and the toolchain in `lean/lean-toolchain`, run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/width.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The finite checks enumerate simple cubic graphs on eight labels, verify the width multiplicities and compare integral cuts and component tables to exhaustive optimization on small examples. They exercise the proof steps with supplied seeds and colour patterns. They do not implement the vector relaxation or run the asymptotic algorithm.

To replay the [archive](submission.zip), extract into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Lean, Nanoda and verified Con-Ron check the numbered statements. The probability estimates, vector construction and algorithmic guarantees remain manuscript arguments.
