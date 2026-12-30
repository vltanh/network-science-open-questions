# Cubic savings in diameter-three augmentation

[Hexagon Math](https://hexagonmath.org/abs/2612.12436v1) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formalization guide](docs/REPORT.md) · [Challenge](lean/palomar/DiameterThree/Challenge.lean) · [Solution](lean/palomar/DiameterThree/Solution.lean) · [Comparator](lean/palomar/DiameterThree/comparator.json)

## The question and the answer

[Alon, Gyárfás and Ruszinkó](../../../questions/alon2000.2.json) suggested that reducing a graph of order $n$ and maximum degree $D$ to diameter at most three costs at least $n-O(D^2)$ added edges. The answer is **no**. For every $D\ge3$ and $n\ge(\lfloor D/3\rfloor+1)^3$, a connected graph of maximum degree exactly $D$ admits an augmentation with at most $n-D^3/27$ edges.

The core consists of triples. A plane meets every closed neighbourhood. Joining this plane to a hub puts the whole core within two steps of that hub. Subdividing an edge of the core lets every larger order use the same construction. See [the elementary Lean proof](lean/DiameterThree/SavingCube.lean).

## How much can the starting graph save?

Let $S(n,D)$ be the maximum saving relative to $n$ edges at initial degree bound $D$. As $D\to\infty$, the saving is asymptotic to $\min(n,D^3)$ uniformly over positive orders, including when the starting graph must be connected. At every sufficiently large degree, each prescribed positive order up to a fixed fraction of $D^3$ permits zero cost. The paper characterizes when a prescribed saving in this range can be exceeded at actual degree $D$.

For $D\ge7$, the ordinary Moore bound $M=D^3-D^2+D+1$ limits the saving. At order $M$ the [determinant argument](lean/DiameterThree/Robust.lean) gives a cost of at least $(1/(2\sqrt8)-o(1))D^{3/2}$. It remains open here whether the saving can exceed the largest order attainable without adding edges.

## Reproduction

Use Python 3.11 or later with assertions enabled, the pinned Lean toolchain and a system supporting bubblewrap. Run from this directory.

~~~sh
sha256sum -c MANIFEST.sha256
sha256sum -c submission.zip.sha256
python3 -B checks/challenge.py
python3 -B checks/diameter.py
(cd lean && lake exe cache get && lake build)
(cd lean && lake env lean scripts/Audit.lean)
(cd lean && lake env lake comparator --config=palomar/DiameterThree/comparator.json)
python3 -B checks/replay.py
~~~

The [finite checks](checks/diameter.py) enumerate edge-disjoint graph pairs at small orders. They test the allocation and remote-row inequalities, the product construction, subdivision and degree saturation. The [replay script](checks/replay.py) checks proof dependencies and compares fresh exports of the trusted build using Lean, Nanoda and verified Con-Ron. Extract [the Lean archive](submission.zip) to an empty directory to use a separate checkout. Build it there and pass its path to the replay script from this directory.

For the PDF, run pdfLaTeX in [docs](docs) until the cross-references settle. See [credits](CREDITS.md) for sources, tool use and imported proofs.
