# A cubic bound for the Lawler and Sokal constant

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/ShiftGap/Challenge.lean) · [Comparator](lean/palomar/ShiftGap/comparator.json)

Let $X,Y$ be independent copies of a real random variable of variance one. [Lawler and Sokal](../../../questions/lawler1988.1.json) ask for the infimum over all such laws of

$$
\sup_c \frac{(\mathbb E |(X+c)^2-(Y+c)^2|)^2}{\mathbb E (X+c)^2}.
$$

The draft gives $4\rho^2<\kappa\le324/125$, where $\rho$ is the positive root of $\rho^2(1+\rho)=1$. Thus $2.27936<\kappa\le2.592$. The proof averages the cost at the negative of an independent observation. A planar determinant bound controls the mean denominator after taking square roots.

The law assigning mass $1/10$ to each of $-\sqrt5$ and $\sqrt5$ and the rest to zero attains the upper value. The draft proves optimality among laws on at most three points. The unrestricted value remains open. The [Lean proof](lean/ShiftGap) establishes the non-strict cubic bound, the witness and the scalar inequality used in the triangle argument. See [formal scope](docs/alignment.md) for the other steps.

## Reproduction

Use Python 3.11 or later, the [Lean toolchain](lean/lean-toolchain) and the [pinned dependencies](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/shifts.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [exact checks](checks/shifts.py) compare finite-law suprema with exhaustive signs. The extreme sign patterns switch in order of the pair midpoints, since projection gives the sign of a linear function of that midpoint. The script checks the witness, the cubic threshold and finite grids. Its optional `--grid N` mode enumerates the grid probabilities of the paper and prints the grid minimum and bounds on $\sqrt\kappa/2$. The enumeration grows rapidly and the enclosure can be loose for small $N$.

For a fresh replay, extract [the archive](submission.zip) into an empty directory. Run `lake build` there and `python3 -B checks/replay.py /path/to/extracted/project` from this package. [The replay script](checks/replay.py) checks the axioms and uses Lean, Nanoda and verified Con-Ron. See [CREDITS.md](CREDITS.md) for sources and review.
