# The Lovász number of graphs with small independence number

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Finite checks](checks/theta.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/ThetaCube/comparator.json) · [Credits](CREDITS.md)

[Alon and Kahale](../../../questions/alon1998-approximating.1.json) ask how large the Lovász number can be with a given independence number. For large fixed $k$ the lower exponent under $\alpha(G)<k$ is at least $1-O((\log k)/\sqrt{k})$ in the draft. Its distance to $1-2/k$ is $o(1/\log k)$. The exact exponent for fixed $k\ge4$ remains open.

The construction adds a common coordinate to sign vectors to make a specific Hamming distance give exact orthogonality. At that distance the cube has many pairs between any two sufficiently large subsets of one parity class. Counting ordered samples and taking tensor powers gives the lower bound, a bipartite variant and graphs with $\vartheta(G)/\alpha(G)\gg n/(\log n)^3$.

A weighted cubic identity and neighborhood induction give an upper bound with leading coefficient $432^{-1/(3k)}$ for fixed $k\ge4$. Theorem D evaluates the Lovász number of the complement of the [split Cayley hexagon example](https://arxiv.org/abs/2609.32461v2). Its order is $n^{2/5}$. The square-root possibility for the maximum remains open. The draft awaits expert review.

## Reproduction

~~~sh
python3 -B checks/theta.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The Python standard library checks use exact arithmetic. They compare the distance spectrum with enumeration, test tensor products and sample bounds with repetitions, and verify the weighted identities on small examples and the hexagon spectral arithmetic.

The [formal comparison](docs/alignment.md) covers the finite sampling criterion, the weighted cubic identity, the conditional induction and the support certificate. The geometric, spectral and asymptotic applications remain manuscript arguments. To verify the [archive](submission.zip), extract it into an empty directory, run `lake build` there and run `python3 -B checks/replay.py /path/to/extracted/project` here. Replay uses Lean, Nanoda and verified Con-Ron.
