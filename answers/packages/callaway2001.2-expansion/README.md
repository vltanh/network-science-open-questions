# A matrix product for component sizes in a growing random graph

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Credits](CREDITS.md)

[Callaway et al.](https://doi.org/10.1103/PhysRevE.64.041902) ask for an exact solution of their differential equation and a closed form for the size distribution. This draft gives a finite, nonrecursive product for every probability. The corresponding series converges absolutely on the closed unit disk. An elementary or fixed-length special function expression for the entire generating function remains open.

Let $\lambda=2\delta$, with $\delta$ the edge insertion probability. For $n\ge1$ take matrices indexed by $0,\ldots,n+1$. Their entries vanish unless $1\le j\le i+1$, where

$$M_k(i,j)=\frac{j}{j+\lambda k}\prod_{s=j+1}^{i+1}\frac{\lambda k}{s+\lambda k}.$$

The limiting probability of size $n$ at a uniform vertex is $b_n=(M_1\cdots M_n)(0,1)$. The generating function $g(z)=\sum b_nz^n$ satisfies $g+\lambda z(1-g)g'=z$. Omitting sizes at least $N$ costs at most $4/N$ on the closed unit disk, and at most $1/(\lambda N)$ for $\lambda>0$. For a uniform component the probabilities are proportional to $b_n/n$. For a uniform vertex the mass at infinity is $1-g(1)$.

The product computes coefficients of all powers of $g$. In the walk of Section 1, $\lambda n b_n$ is the probability of first reaching height zero at total population $n$. The renewal identity in Section 5 recovers the finite susceptibility in [Janson and Riordan, equation (6.51)](https://arxiv.org/abs/0905.0437).

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain) with Mathlib. From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/examples.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For an isolated replay, unpack [the source archive](submission.zip) into an empty directory. Build there with `lake build` and run `python3 -B checks/replay.py /path/to/extracted/project` from this package. The script checks shared definitions, proof dependencies and the [comparison targets](lean/palomar/ClusterLaw/comparator.json), then compares fresh exports using Lean, Nanoda and verified Con-Ron. Only the Challenge statements use `sorry`.

Lean covers the product formula, its coefficient characterization and uniqueness, complex differential equation, truncation, mass, renewal and exact susceptibility. The graph limit, sampling interpretation, walk construction and the link to the giant fraction are manuscript arguments. Expert review remains open. The [Lean code](lean) uses the [Apache 2.0 license](lean/LICENSE).
