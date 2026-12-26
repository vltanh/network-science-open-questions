# Unlabelled blocks by order and size

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/UnlabelledBlocks/Challenge.lean) · [Comparator](lean/palomar/UnlabelledBlocks/comparator.json)

[Riddell and Uhlenbeck](../../../questions/riddell1953.2.json) call a connected graph without an articulation vertex a star. Their $\sigma(n,m)$ counts isomorphism classes of stars on $n$ vertices with $m$ edges. At $n\ge3$ these are the 2-connected graphs. The convention includes the single edge and excludes the singleton.

The [published enumeration](../../literature--riddell1953.2.json) uses cycle indices. Section 2 gives a finite alternative. For a vertex permutation, choose whole edge orbits. Use inclusion and exclusion over missed cuts, then average over permutations. This applies to every vertex connectivity requirement $r$ with $n>r$. Even the list of cut subfamilies can be very large.

## The connectivity window

Write $N_n=\binom n2$, $A(n,m)=\binom{N_n}{m}/n!$, $d=2m/n$, and let $C_r(n,m)$ count unlabelled $r$-vertex-connected graphs. For fixed $r\ge1$ and fixed $1/2<\beta<B$, uniformly at $\beta\log n\le d\le B\log n$ the draft gives

$$
 C_r(n,m)\sim A(n,m)\exp\left(-ne^{-d}\sum_{i=0}^{r-1}\frac{d^i}{i!}\right).
$$

The same estimate holds for minimum degree at least $r$. It is relative even when this class is exponentially rare. The [published threshold comparison](../../literature--riddell1953.2--threshold.json) gives the bounded window for blocks. Across all feasible sequences of edge counts the star fraction among all unlabelled graphs tends to one exactly when $d-\log n-\log\log n\to+\infty$.

## Counting by edges

Put $\mathcal Z_r(m)=\sum_n C_r(n,m)$ and let $x\log x=2m$. [Walsh and Wright](https://doi.org/10.1112/jlms/s2-18.3.397) conjectured a zero limit for the ratio of successive connectivity classes at fixed large size. For each fixed $r\ge1$, the draft obtains

$$
 \frac{\mathcal Z_{r+1}(m)}{\mathcal Z_r(m)}\sim\exp\left(-\frac{(\log x)^r}{r!}\right).
$$

In either class the order is asymptotically Gaussian around $x$ on scale $\sqrt{x/(1+\log x)}$. The comparison uses local estimates at the typical orders and separate upper bounds for the tails.

## Exceptional classes and small excess

Theorem 4 gives the precise ranges for equations (36) and (37) of the [1953 paper](https://doi.org/10.1063/1.1698742). Above the threshold for $(h+1)$-connectivity, almost all graphs of connectivity exactly $h$ come from adjoining a vertex to a distinguished $h$-subset. The parent count retains its automorphisms, which matter at very high densities. For $h=1$ this is a leaf at a marked vertex. Summing over edge counts at order $n$ gives $\sim 2^{N_{n-1}}/(n-2)!$ connected nonstars.

For $j=m-n$ fixed and positive, the count is eventually quasipolynomial. Let $s(n,m)$ be the labelled star count. At $j=1$ a persistent interchange of branch vertices gives $\sigma/(s/n!)\to2$. At $j=2$ the ratio is $1+9/(2n)+O(n^{-2})$. For $j\to\infty$ with $j=o(\sqrt n)$, the relative correction $\sigma/(s/n!)-1$ is asymptotic to $3j/(2n)$.

## Verification

Lean proves the exact cut enumeration, finite permutation bounds, coefficient inequalities, subdivision estimates and a transfer theorem for the size ratio under explicit central and tail hypotheses. The estimates establishing those hypotheses and the unconditional asymptotic theorems are mathematical proofs in the manuscript. [Statement correspondence](docs/REPORT.md) specifies the scope.

From this directory, use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/blocks.py
(cd lean && lake build)
python3 checks/replay.py
```

[Finite checks](checks/blocks.py) compare graph relabelling, the cut sieve and the subdivision formulas. They also test extensions of marked graphs and enclose the numerical constants of the low-degree argument by rational intervals.

The [archive](submission.zip) places the contents of `lean/` at its root with [pinned dependencies](lean/lake-manifest.json). The [challenge](lean/palomar/UnlabelledBlocks/Challenge.lean) contains statement placeholders. The [solution](lean/palomar/UnlabelledBlocks/Solution.lean) imports the proofs independently. [Replay](checks/replay.py) assumes a trusted local build, audits dependencies on axioms and compares fresh exports with Lean, Nanoda and verified Con-Ron.

[Credits](CREDITS.md) identify the research and verification roles.
