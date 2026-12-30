# Vector sums and the extremal Lovász number

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Finite checks](checks/allocation.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/ThetaSum/comparator.json) · [Credits](CREDITS.md)

Let $L_k(n)$ be the largest length of the sum of $n$ unit vectors among every $k$ of which there is an orthogonal pair. Let $F_k(n)$ maximize the Lovász number of an $n$-vertex graph with independence number below $k$. The draft proves

$$
\frac{\sqrt 3}{2}\sqrt{nF_k(n)}\le L_k(n)\le\sqrt{nF_k(n)}.
$$

The lower bound allocates orthogonal copies to vectors with large handle scores. Theorem A gives the exact worst ratio for arbitrary lists of scores. A graph optimum need not realize the worst list.

The pointwise comparison makes [Alon and Kahale's tightness question](../../../questions/alon1998-approximating.3.json) equivalent to attaining order $n^{1-2/k}$ in the [Lovász number problem](../../../questions/alon1998-approximating.1.json). For fixed $k\ge4$ this remains open. At $k=4$ the length lies between orders $n^{7/10}$ and $n^{3/4}$ using the [companion draft](../alon1998-approximating.1-theta/docs/paper.pdf).

## Reproduction

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/allocation.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The Python checks compare greedy allocations with exhaustive search, test scores attaining the finite constants and build orthogonal copies in coordinates, using floating point arithmetic.

For a fresh build extract [the archive](submission.zip) into an empty directory, run `lake build` there and run `python3 -B checks/replay.py /path/to/extracted/project` here. Replay uses Lean, Nanoda and verified Con-Ron. The formal results include the allocation, quadratic envelope and the finite vector construction. The sharp constant calculation, graph applications and asymptotics are manuscript arguments.
