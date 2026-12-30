# Counting labelled tournaments with prescribed scores is #P-complete

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/ScoreLift/comparator.json) · [Credits](CREDITS.md)

[Kannan, Tetali and Vempala](../../../questions/kannan1999.9.json) ask about exact counting given the outdegree of each labelled player. The draft gives a deterministic polynomial-time Turing reduction from counting binary tables with prescribed margins. The queries are realizable and, for any fixed $\alpha>0$, can be confined to scores within $N^\alpha$ of the mean on $N$ players. The result yields hardness for Kostka numbers of staircase shape.

The binary table result is due to [Panova](https://hexagonmath.org/pdf/2611.01117v1). The manuscript gives a group action proof of the required congruence and the reduction from the permanent. The result for labelled tournaments concerns the exact count. It leaves counting isomorphism classes and hardness for a constant deviation bound open. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/scores.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/scores.py) compare direct enumeration with a recurrence on sorted scores. They test equal and unequal margins, zero and full columns, the rotational factors, regular tournament counts, padding, Landau inequalities and the repeated-margin congruence in the appendix.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
