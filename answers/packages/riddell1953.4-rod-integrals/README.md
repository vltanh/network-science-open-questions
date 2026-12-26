# Star integrals for hard rods at large order

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/RodIntegrals/Challenge.lean) · [Comparator](lean/palomar/RodIntegrals/comparator.json)

[Riddell and Uhlenbeck](../../../questions/riddell1953.4.json) attach a separate integral to each 2-connected graph type. For a graph $G$ on $n$ vertices with $k$ edges and rods of length $b$, the bulk integral per unit length is $(-1)^k b^{n-1}Z(G)$. Here $Z(G)$ is the volume with one coordinate pinned to zero and edge differences smaller than one in absolute value.

[Labelle, Leroux and Ducharme](../../literature--riddell1953.4--simplex.json) give an exact simplex count. Published [deletion formulas](../../literature--riddell1953.4--topology.json) imply that $Z/n$ can tend to $1$ or $5/3$ at the same $k=\binom n2-n+3$. The graph matters even at leading order.

## A relative equivalent for every graph sequence

Use a mesh of width $1/M$. Assign integer cells to vertices, requiring that the anchor cell lie between $0$ and $M-1$ and that adjacent cell indices differ by at most $M$. Orient each edge at equality from the higher cell to the lower. Retain the assignment if every weak component $D$ of these arrows has size at most $r$. Count the orders $e(D)$ respecting all its arrows. Then

$$
 A_{M,r}=M^{-n}\sum_{\text{retained assignments}}\prod_D\frac{e(D)}{|D|!}.
$$

If $18M\log M\le n$, take $r=\lceil(1+\sqrt{18M\log M/n})n/M\rceil$. The relative error is between zero and $M^{-2}$. For $M\to\infty$ with $M\log M=o(n)$ this gives a relative equivalent with local orders of size at most $(1+o(1))n/M$. The leading cutoff is sharp on complete graphs. A tree traversal can require up to $M(2M+1)^{n-1}$ assignments. The manuscript treats arbitrary finite vessel lengths as well.

## More explicit laws

- **Sparse graphs.** Let $\tau$ count spanning trees, $g=k-n+1$, and $h_e$ be the probability a uniform spanning tree omits edge $e$. For $\sum h_e^3=o(1)$,

$$
 Z(G)\sim\frac{2^k}{\sqrt\tau}
     \left(\frac{3}{2\pi}\right)^{g/2}
     \exp\left(-\frac3{20}\sum_e h_e^2\right).
$$

- **Fixed cycle rank.** For a uniform labelled star with fixed $g\ge2$, $k^{g/2}2^{-k}Z$ has a limit given by a random cubic kernel with Dirichlet path lengths. Its moments converge up to every order below four. The fourth moment grows on the scale $(\log k)^{g-1}$.
- **Dense graphs.** At edge density tending to $p>0$, the sharp asymptotic lower bound for $Z/n$ is $\prod_{j\ge1}(1-(1-p)^j)^{-1}$. Quasirandom graphs with linear minimum degree attain it. In the uniform labelled fixed-edge model for $0<p<1$, the manuscript gives the mean correction and the Gaussian limit at fluctuation scale $n^{-3/2}$.

## Verification

The Lean development starts with the published pinned count. It proves the relative equivalent, its finite guarantee, the factorization over components and the complete-graph identity. The passage from integrals to simplices and the other asymptotic laws have mathematical proofs in the manuscript. [Statement correspondence](docs/REPORT.md) describes the boundary.

From this directory, use Python 3.11 or later and the toolchain in [lean-toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/rods.py
(cd lean && lake build)
python3 checks/replay.py
```

[Computational checks](checks/rods.py) compare integer-point interpolation, mesh sums, finite-vessel spacings, path convolutions and Ferrers counts. The log-density example uses floating point arithmetic after exact evaluation of the central density.

The [archive](submission.zip) contains the contents of `lean/` at its root with [pinned dependencies](lean/lake-manifest.json). The [challenge](lean/palomar/RodIntegrals/Challenge.lean) contains statement placeholders. The [solution](lean/palomar/RodIntegrals/Solution.lean) imports the proofs independently. [Replay](checks/replay.py) assumes a trusted local build, audits dependencies on axioms and compares fresh exports with Lean, Nanoda and verified Con-Ron.

[Credits](CREDITS.md) identify the research and verification roles.
