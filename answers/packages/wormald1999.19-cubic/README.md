# Disconnection and small components in the random d-process

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof map](docs/alignment.md) · [Challenge](lean/palomar/LateClique/Challenge.lean) · [Solution](lean/palomar/LateClique/Solution.lean) · [Credits](CREDITS.md)

Start with $n$ labelled vertices and no edges. Repeatedly add an edge chosen uniformly from the missing pairs whose endpoints both have degree below $d$. Stop when there is no such pair. Let $D_n$ denote disconnection of the terminal graph and $R_n$ a $d$-regular finish.

[Wormald's Conjecture 6.1](https://doi.org/10.1017/CBO9780511721335.010) predicts an inverse-square disconnection probability given a cubic finish, with a constant near $0.25$. In fact, for each fixed $d\ge3$ and $dn$ even,

$$
\Pr(D_n\mid R_n)\sim C_d(\log n)^{1-d^2},\qquad ((d-1)!)^{d+1}<C_d<\infty.
$$

For $d=3$, $74.310319<C_3<74.310321$. The probability times $n^2$ tends to infinity even by the elementary reservation argument in Section 2. A prescribed set of $d+1$ vertices can wait untouched until the others have degree $d$. Given disconnection and a regular finish, a clique on $d+1$ vertices and a connected remainder occur with probability tending to one.

Without conditioning, put $a=1$ if $d(n-1)$ is even and $a=2$ otherwise. Then

$$
\Pr(D_n)\sim\frac{(2a-1)!!}{a!}\left(\frac{(d-1)!}{(\log n)^{d-1}}\right)^a.
$$

Given disconnection, the typical graph consists of $K_a$ and a connected regular remainder. For a regular finish, Theorems B and C and Corollaries 1 and 3 give asymptotics for every prescribed fixed regular graph isolated from the remaining vertices, joint factorial moments of component counts, and the tail and labelled shape of the graph outside the largest component. For example, given a regular finish with at least six vertices outside the largest component in the cubic process, the probability that those vertices form a triangular prism tends to a value between $0.87027675$ and $0.87027677$.

## The last short cycles

[Companion article](docs/cycles.pdf) · [TeX source](docs/cycles.tex) · [Proof map](docs/cycles-alignment.md) · [Challenge](lean/palomar/LastCycles/Challenge.lean) · [Solution](lean/palomar/LastCycles/Solution.lean)

[Harangi and Márton, Section 6](https://arxiv.org/abs/2612.10804) ask whether the fixed-time mean and Poisson law for cycles pass to termination. For every fixed $d\ge2$ the terminal counts at any fixed finite set of lengths have an independent Poisson limit in polynomially weighted variation. This holds unconditionally and given a regular finish along $dn$ even. [Ruciński and Wormald](https://doi.org/10.1214/aoap/1034625259) proved the fixed-length degree-two Poisson law.

Write $\rho_\ell(x)$ for the limiting mean at exposure $x$ and $\mu_\ell$ for its limit at infinity. Theorem 10 gives

$$
\mu_\ell-\rho_\ell(x)\sim\frac{(d-1)^\ell\mathrm{Cat}_{\ell-1}}{2(\ell-1)x^{\ell-1}}.
$$

The Lean proof starts from the finite chain and covers the numbered results using the differential system for $\rho_\ell$. Section 6 gives a separate analytic proof for the point process marked by transformed exponential offer times. It implies that the unconditional finite-size deficit $\mu_\ell-\mathbb E C_\ell$ is asymptotic to the displayed expression at $x=\log n$. The marked approximation, this finite-size estimate and the identification of the profile with an integral density are outside Lean.

## Verification

The [proof map](docs/alignment.md) connects each numbered result to its Lean declaration. The development starts with the [uniform ordered-pair process](lean/LateClique/Process.lean). The comparison checks use the [pinned Lean toolchain](lean/lean-toolchain) and [Mathlib revision](lean/lakefile.toml). From the package directory, use Python 3.11 or later and run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/tail.py
python3 -B checks/bounds.py
python3 -B checks/cycles.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [cycle tests](checks/cycles.py) compare the transition law with permutations of offers on small graphs, check the Catalan recursion and numerically integrate the degree-two triangle profile.

The [audit](lean/scripts/Audit.lean) checks the axioms of the implementation and records which results are used in the proofs. [Replay](checks/replay.py) exports each Challenge and Solution independently and invokes Comparator with Lean, Nanoda and verified Con-Ron. The `sorry` markers in the Challenge specify the statements for comparison. The Solution and the proof library use only the standard Lean axioms. To check the [Lean archive](submission.zip), extract it in an empty directory, run `lake build` there and pass that directory as the argument to `checks/replay.py`.

The [finite enumeration](checks/tail.py) tests cubic reservation and disconnection at order eight. The [interval calculation](checks/bounds.py) checks the terminal recurrence against direct pair enumeration and computes the displayed numerical bounds using integers and fractions. Lean proves the error inequalities for arbitrary targets. Evaluating the intervals and recognizing the cubic shapes in the numerical examples are separate calculations.

## Literature

[Ruciński and Wormald](https://doi.org/10.1017/S0963548300000183) established saturation with high probability. Their [connectedness theorem and simulations](https://www.austms.org.au/Publ/JAustMS/V72P1/pdf/y11.pdf#page=2) concern this process, including the conditional cubic statistic. Their [sharp saturation analysis](https://arxiv.org/abs/2311.04743) gives the leading failure probabilities. In the odd cubic case, their Theorem 1.2, Claim 7.1 and equation (7.3) imply the isolated-vertex asymptotic.

[Harangi and Márton](https://arxiv.org/abs/2612.10804) use cycles to distinguish the process from the uniform regular model for $d\ge31$. The rates here concern events of vanishing probability in both models. The project [companion manuscript](https://github.com/vltanh/network-science-open-questions/blob/3b81f168561fc13a4bc28c8000da3824d1925389/answers/packages/wormald1999.20-connectivity/docs/paper.pdf) concerns vertex connectivity under deletions and expansion. The disconnection argument in this package is self-contained.
