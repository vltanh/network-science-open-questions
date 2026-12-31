# Disconnection in the random d-process and Wormald's cubic conjecture

[Hexagon preprint](https://hexagonmath.org/abs/2612.11491v2) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2612.11491v2) · [Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof map](docs/alignment.md) · [Challenge](lean/palomar/LateClique/Challenge.lean) · [Solution](lean/palomar/LateClique/Solution.lean) · [Credits](CREDITS.md)

Start with $n$ labelled vertices and no edges. Repeatedly add an edge chosen uniformly from the missing pairs whose endpoints both have degree below $d$. Stop when there is no such pair. Let $D_n$ denote disconnection of the terminal graph and $R_n$ a $d$-regular finish.

[Wormald's Conjecture 6.1](https://doi.org/10.1017/CBO9780511721335.010) predicts an inverse-square disconnection probability given a cubic finish, with a constant near $0.25$. [Zixuan He’s Theorem 3](https://worldresearchstate.com/research/papers/WRS-P009476/v/1/paper.pdf#page=6) gives the logarithmic rate for $d=3$ and identifies the isolated clique. A discrete recurrence gives the law for every fixed degree limit and the history of the edges. For each fixed $d\ge3$ and $dn$ even,

$$
\Pr(D_n\mid R_n)\sim C_d(\log n)^{1-d^2},\qquad ((d-1)!)^{d+1}<C_d<\infty.
$$

For $d=3$, $74.310320052973<C_3<74.310320052978$. The probability times $n^2$ tends to infinity even by the elementary reservation argument in Section 2. A prescribed set of $d+1$ vertices can wait untouched until the others have degree $d$. Given disconnection and a regular finish, a clique on $d+1$ vertices and a connected remainder occur with probability tending to one.

Without conditioning, put $a=1$ if $d(n-1)$ is even and $a=2$ otherwise. Then

$$
\Pr(D_n)\sim\frac{(2a-1)!!}{a!}\left(\frac{(d-1)!}{(\log n)^{d-1}}\right)^a.
$$

Given disconnection, the typical graph consists of $K_a$ and a connected regular remainder. For a regular finish, Theorems 8 and 26 and Corollaries 9 and 27 give asymptotics for every prescribed fixed regular graph isolated from the remaining vertices, joint factorial moments of component counts, and the tail and labelled shape of the graph outside the largest component. For example, given a regular finish with at least six vertices outside the largest component in the cubic process, the probability that those vertices form a triangular prism tends to a value between $0.87027675$ and $0.87027677$.

## The order of the edges

Given disconnection and a regular finish, one can reconstruct the entire list of accepted edges up to an error tending to zero in total variation. Choose a uniform set of $d+1$ vertices, run the ordinary process on the complement without conditioning it and insert the clique edges according to an independent random schedule. Theorem 28 gives the joint limit for every prescribed isolated regular graph. Theorem 29 gives the reconstruction for a random location.

A clique edge's rank is the number of exterior edges accepted later. The first rank has a limiting tail proportional to the reciprocal of the rank. In the cubic case, conditional on a disconnected cubic finish, the limiting probability that some $K_4$ lies entirely in a final segment is

| Final edges | Limiting probability |
| --- | --- |
| $6$ | $16/C_3$, between $0.21531$ and $0.21532$ |
| $8$ | Between $0.46362$ and $0.46363$ |
| $9$ | Between $0.53754$ and $0.53755$ |

The shortest such segment has median length nine for all sufficiently large even orders. Its mean tends to infinity even when the length is recorded as zero on runs without a clique.

## The last short cycles

[Companion article](docs/cycles.pdf) · [TeX source](docs/cycles.tex) · [Proof map](docs/cycles-alignment.md) · [Challenge](lean/palomar/LastCycles/Challenge.lean) · [Solution](lean/palomar/LastCycles/Solution.lean)

[Harangi and Márton, Section 6](https://arxiv.org/abs/2612.10804) ask whether the fixed-time mean and Poisson law for cycles pass to termination. For every fixed $d\ge2$ the terminal counts at any fixed finite set of lengths have an independent Poisson limit in polynomially weighted variation. This holds unconditionally and given a regular finish along $dn$ even. [Ruciński and Wormald](https://doi.org/10.1214/aoap/1034625259) proved the fixed-length degree-two Poisson law.

Write $\rho_\ell(x)$ for the limiting mean at exposure $x$ and $\mu_\ell$ for its limit at infinity. Theorem 10 gives

$$
\mu_\ell-\rho_\ell(x)\sim\frac{(d-1)^\ell\mathrm{Cat}_{\ell-1}}{2(\ell-1)x^{\ell-1}}.
$$

The Lean proof starts from the finite chain and covers the numbered results using the differential system for $\rho_\ell$. Section 6 gives a separate analytic proof for the point process marked by transformed exponential offer times. It implies that the unconditional finite-size deficit $\mu_\ell-\mathbb E C_\ell$ is asymptotic to the displayed expression at $x=\log n$. The marked approximation, this finite-size estimate and the identification of the profile with an integral density are outside Lean.

## Verification

The [Hexagon archive](https://hexagonmath.org/src/2612.11491v2) contains the disconnection paper and its Lean project. Run `python3 -B anc/unpack.py` at the extracted root and follow `anc/README.md`. The project in this package includes the companion on short cycles.

The [proof map](docs/alignment.md) connects each numbered result to its Lean declaration. The development starts with the [uniform ordered-pair process](lean/LateClique/Process.lean). The comparison checks use the [pinned Lean toolchain](lean/lean-toolchain) and [Mathlib revision](lean/lakefile.toml). From the package directory, use Python 3.11 or later and run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/tail.py
python3 -B checks/bounds.py
python3 -B checks/adjoint.py
python3 -B checks/schedules.py
python3 -B checks/cycles.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [cycle tests](checks/cycles.py) compare the transition law with permutations of offers on small graphs, check the Catalan recursion and numerically integrate the degree-two triangle profile.

The [audit](lean/scripts/Audit.lean) checks the axioms of the implementation and records which results are used in the proofs. [Replay](checks/replay.py) exports each Challenge and Solution independently and invokes Comparator with Lean, Nanoda and verified Con-Ron. The `sorry` markers in the Challenge specify the statements for comparison. The Solution and the proof library use only the standard Lean axioms. To check the [Lean archive](submission.zip), extract it in an empty directory, run `lake build` there and pass that directory as the argument to `checks/replay.py`.

The [finite enumeration](checks/tail.py) tests cubic reservation and disconnection at order eight. The [schedule tests](checks/schedules.py) enumerate successful words, check the minimum rank for competing cliques and compute the cubic timing probabilities by direct pair recursion. The [adjoint calculation](checks/adjoint.py) constructs the polynomial bounds used in the Lean certificate and checks the integer totals. Lean proves the rational bounds on $C_3$, the timing intervals and the mean and median claims. The [interval calculation](checks/bounds.py) evaluates the general error inequalities. The higher-degree decimal examples, component ratios and graph classifications use separate calculations.

## Literature

[Ruciński and Wormald](https://doi.org/10.1017/S0963548300000183) established saturation with high probability. Their [connectedness theorem and simulations](https://www.austms.org.au/Publ/JAustMS/V72P1/pdf/y11.pdf#page=2) concern this process, including the conditional cubic statistic. Their [sharp saturation analysis](https://arxiv.org/abs/2311.04743) gives the leading failure probabilities. Their Theorem 1.5 implies a lower bound that already refutes the inverse-square scale after a diagonal argument and a completion step, as explained in Section 2.4. In the odd cubic case, their Theorem 1.2, Claim 7.1 and equation (7.3) imply the isolated-vertex asymptotic. The cut estimates show that other disconnections have smaller order.

[Harangi and Márton](https://arxiv.org/abs/2612.10804) use cycles to distinguish the process from the uniform regular model for $d\ge31$. The rates here concern events of vanishing probability in both models. For deletion of vertices, see [He, Theorem 2](https://worldresearchstate.com/research/papers/WRS-P009476/v/1/paper.pdf#page=5), [Wang, Theorem 1.1](https://doi.org/10.5281/zenodo.25777654) and [Vertex connectivity and expansion of the random $d$-process](../wormald1999.20-connectivity/docs/paper.pdf).
