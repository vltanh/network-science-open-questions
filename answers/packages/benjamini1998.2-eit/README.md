# An intersection gap above the bond percolation threshold

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/StarGap/comparator.json) · [Credits](CREDITS.md)

The [question](../../../questions/benjamini1998.2.json) asks whether every parameter above the bond percolation threshold is attainable for exponential intersection tails of two independent paths.

The draft gives a negative answer for every nearest-neighbor lattice $\mathbb Z^d$ with $d\ge3$. There are $0<q<p_c<T<1$ such that every law of paths to distance $n\ge2$ satisfies

$$
\mathbb E[T^{-I}]\ge q/\pi_n(q).
$$

Here $I$ counts common edges of independent paths and $\pi_n(q)$ is the probability of reaching distance $n$ in independent bond percolation at density $q$. The bound extends to bounded-degree graphs of minimum degree at least four with $0<p_c<1$ and uniformly bounded detours between neighbors of each deleted vertex. In particular it covers vertex-transitive graphs of degree at least four with no cut vertex and $p_c<1$.

A perturbation of the joint law of incidences at each vertex leaves single path probabilities unchanged at $T$ and never increases pair probabilities. A local detour argument compares connection probabilities to those at $q$. The optimal lattice parameter and a classification across Cayley graphs remain open here.

[Lean](docs/alignment.md) verifies the star identities, local comparison and finite moment estimates. The graph construction, verification of the hypotheses and deduction for paths to infinity are manuscript proofs.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/stars.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract the [archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [exact checks](checks/stars.py) enumerate star colorings and the port states between opposite terminals on an octahedron. They check the intermediate switches, terminal comparison, path-dependent normalization and intersection energy. They include the sign obstruction at degree three.
