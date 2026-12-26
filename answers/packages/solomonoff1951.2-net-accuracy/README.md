# The error in the random-net approximation

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/NetAccuracy/Challenge.lean) · [Comparator](lean/palomar/NetAccuracy/comparator.json)

[Solomonoff and Rapoport](../../../questions/solomonoff1951.2.json) ask how well a recursion on expected counts predicts the fraction reachable by directed paths from a seed. Each line independently chooses a uniform vertex. The seed counts, and the same target may occur repeatedly.

Write $\rho(a)$ for the positive root of $\rho=1-e^{-a\rho}$ when $a>1$. For a constant integer outdegree the limiting answer is $\rho(a)$. The source permits a nonintegral average without specifying how the degrees are assigned. For [independent degrees with a fixed law](../../literature--solomonoff1951.2--emissions.json) the answer is $\rho(a)$ times the survival probability of the corresponding branching process. A Poisson law gives $\rho(a)^2$. [Prescribed positive degrees in fixed proportions](../../literature--solomonoff1951.2--types.json) give $\rho(a)$.

## What the approximation controls

For a prescribed list of degrees in uniform random order, or independent degrees with a common law, the recursion is an upper bound at every depth. At limiting mean $a>1$, the possible limiting means fill $[0,\rho(a)]$, even for positive degrees. With a cap $o(\sqrt N)$ on positive degrees the answer is always $\rho(a)$.

The [manuscript](docs/paper.pdf) gives the exact range at the critical scale. If the excess over one is capped at $\Delta_N$ with $\Delta_N/\sqrt N\to s>0$, its lower endpoint is

$$
\rho(a)\,\mathbb E[1-e^{-(a-1)Y/s}], \qquad \Pr(Y>y)=e^{-y^2/2}\quad(y\ge0).
$$

The lower endpoint comes from concentrating the excess onto as few vertices as the cap permits. At the upper endpoint, rounding the mean to adjacent integers gives the sharpest accuracy. For bounded positive degrees, equations (14) and (15) give explicit first order errors for both the large-population root and the finite prediction. Theorem 5 distinguishes a fixed degree assignment with a specified seed, for which concentrating lines at the seed can raise the upper endpoint.

## Verification

The Lean results cover the uniformly assigned list model in Theorems 1 and 2, the scalar roots and finite moment bounds. The later sections, including the critical interval, independent laws, fixed seed extrema and first order errors, have mathematical proofs in the manuscript. [Statement correspondence](docs/REPORT.md) gives the hypotheses and explains the discovery-order representation.

From this directory, use Python 3.11 or later and the toolchain in [lean-toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/accuracy.py
(cd lean && lake build)
python3 checks/replay.py
```

[Accuracy checks](checks/accuracy.py) compare exact enumeration with the target deletion identity and the waiting-time calculation. The larger population examples use floating point arithmetic.

The [archive](submission.zip) contains the contents of `lean/` at its root, with [pinned dependencies](lean/lake-manifest.json). [Challenge](lean/palomar/NetAccuracy/Challenge.lean) contains statement placeholders. [Solution](lean/palomar/NetAccuracy/Solution.lean) imports the proofs independently. [Replay](checks/replay.py) assumes a trusted local build, audits axiom dependencies and checks fresh exports with Lean, Nanoda and verified Con-Ron.

[Credits](CREDITS.md) identify the research and verification roles.
