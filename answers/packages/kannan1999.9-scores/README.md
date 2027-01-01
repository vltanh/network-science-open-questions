# Counting labelled tournaments with prescribed scores is #P-complete

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/ScoreLift/comparator.json) · [Credits](CREDITS.md)

[Kannan, Tetali and Vempala](../../../questions/kannan1999.9.json) ask about the complexity of counting labelled tournaments when the outdegree of each player is given. The count is #P-complete under deterministic polynomial-time nonadaptive Turing reductions. For every fixed $\alpha>0$, the queries are realizable, every score is within $N^\alpha$ of the mean, and apart from $o(N^\alpha)$ players the scores split equally between symmetric values. Every realizing tournament is strongly connected.

Independent rotations encode a binary table count modulo a prime. [Panova](https://hexagonmath.org/abs/2611.01117v1) and [Liu and Meng](https://arxiv.org/abs/2612.34544v1) establish the input hardness results. The staircase Schur polynomial has the tournament counts as coefficients. This gives the same hardness for staircase Kostka numbers. The reduction leaves the constant-radius case open.

Lean proves the modular formula, realizability, reconstruction, the symmetric score groups, reachability and the polynomial identities. The complexity and asymptotic conclusions use the manuscript arguments. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/scores.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/scores.py) compare direct enumeration with a recurrence on sorted scores. They test the rotational factors, regular tournament counts, the prime interval, padding, strict Landau inequalities, multiplicities and the repeated-margin formula of Panova and of Liu and Meng. The margin cases include infeasible tables with equal totals.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
