# Hard-sphere virial coefficients at a prescribed edge count

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/SphereContributions/Challenge.lean) · [Comparator](lean/palomar/SphereContributions/comparator.json)

[Riddell and Uhlenbeck](../../../questions/riddell1953.5.json) ask for the contribution $B(n,m)$ to a hard-sphere virial coefficient from stars with $n$ vertices and $m$ edges. Here stars are simple 2-connected graphs. In their Mayer convention each edge imposes a distance less than the diameter $a$ and contributes a minus sign. Pairs without edges carry no constraints.

Write $V_a=4\pi a^3/3$ and $A(n,m)=(-1)^{m+1}B(n,m)/V_a^{n-1}$. At the first edge count beyond the cases in the [1953 paper](https://doi.org/10.1063/1.1698742), the draft gives

$$
 A(n,n+2)=a_2 n^{3/2}+\frac{125D}{54}n+O(n^{5/6}),
 \qquad a_2=6.560011496223\ldots,\quad D=-14.892235080675\ldots .
$$

Figure 1 identifies the contributing kernels. The tetrahedron and the cycle with opposite edges doubled both occur in $a_2$. A pair of short parallel chains produces the correction. Section 9 gives the constants with rational error bounds.

## The excess and its growth

For $j=m-n\ge1$, the leading coefficient $a_j$ is a sum over bridgeless cubic multigraphs on $2j$ vertices. Each term integrates a negative power of the spanning tree complement polynomial and divides by the order of the automorphism group acting on vertices and edges. The draft proves convergence at all boundary faces. The normalization of the three-chain coefficient is $a_1=125/27$ under equation (13) of Riddell and Uhlenbeck. Section 9 explains the factors in their printed equations (39) and (48).

Uniformly for $1\le j\le\sqrt n$, the expansion is

$$
 \frac{A(n,n+j)}{n^{3(j-1)/2}}
 = a_j+\frac{D a_{j-1}}{2\sqrt n}
   +O\left(a_j\left[\frac{j^2}n+
      \left(\frac jn\right)^{2/3}\right]\right).
$$

The leading term is a relative equivalent for $j=o(\sqrt n)$ and the correction is an equivalent for the difference for $j=o(n^{1/3})$. The limit of $\sqrt j\,a_j/a_{j-1}$ is positive and finite. Section 5 relates the limit to the action parameter of the three-dimensional cubic field in [Moult and Wang](https://arxiv.org/abs/2610.36025).

## Other edge counts

Let $F=n!A(n,m)/((n-1)\binom{\binom n2}m)$ and $d=2m/n$. Theorem 3 gives a continuous variational rate $\log F=nP(m/n)+o(n)$ uniformly across the feasible range. For diverging $d$ it gives $\log(8^{n-1}F)=\Theta(n/\sqrt d)$. At the complete graph $F$ is the probability that independent uniform points in the unit ball have diameter below one. Section 8 determines the logarithmic order of the [subexponential factor](https://mathoverflow.net/questions/235223) in every fixed dimension at least two.

Section 10 gives a finite relative equivalent with error at most $1/n$ at every feasible edge count. It counts graphs on lattice positions by missed cuts. The computational cost grows rapidly. The large-density leading correction constant and a closed prefactor at general linear density remain open. The signed sum over all edge counts involves a separate cancellation problem.

## Verification

Lean proves the finite relative equivalent for the signed coefficient along arbitrary feasible edge sequences, including varying positive diameters. It proves kernel integrability, the three-chain integral, the finite coloring estimate and a correction-series theorem under explicit return-density bounds. The sparse expansion, consecutive-ratio law and variational rate have mathematical proofs in the [manuscript](docs/paper.pdf). [Statement correspondence](docs/REPORT.md) specifies the hypotheses and scope.

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain) from this directory.

```sh
sha256sum -c MANIFEST.sha256
python3 checks/kernels.py
python3 checks/constants.py
python3 checks/mesh.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root with [pinned dependencies](lean/lake-manifest.json). The [challenge](lean/palomar/SphereContributions/Challenge.lean) uses statement placeholders. The [solution](lean/palomar/SphereContributions/Solution.lean) imports the proofs independently. [Replay](checks/replay.py) assumes a trusted local build, audits axiom dependencies and checks fresh exports with Lean, Nanoda and verified Con-Ron.

[Credits](CREDITS.md) identify the research and verification roles.
