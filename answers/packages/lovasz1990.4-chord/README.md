# How much faster is Frieze's lattice chord walk?

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Frieze/comparator.json) · [Credits](CREDITS.md)

[Lovász and Simonovits](../../../questions/lovasz1990.4.json) ask about Frieze's proposal to resample uniformly on a random coordinate chord. Count one attempt of the adjacent walk $A$ with its [Section 4(f) holding coin](https://www.renyi.hu/~miki/LovaszSimMixN16.pdf), or one full resampling step $F$ including the current point. For a finite connected grid with maximal chord size $m\ge2$, the gaps satisfy

$$\sin^2(\pi/(2m))\gamma_F\le\gamma_A\le\cos^2(\pi/(2m))\gamma_F.$$

The strict improvement in worst-case exponential rate follows from the chord form comparison. The [hybrid Gibbs theorem](https://arxiv.org/abs/2312.12782v4) supplies a general comparison principle. The draft proves the explicit path factors and shows that the infimum of $\gamma_F/\gamma_A$ is one over connected convex lattice examples. Its construction attaches large chambers to alternating points on a common coordinate line. Omitting the adjacent coin can reverse the comparison.

Average chi-squared error over point starts improves at every positive time. From one specified point of a lattice triangle the chord walk has larger total variation distance after five steps. Whether the maximum over point starts is ordered at every finite time remains open here.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/chords.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. The replay audits axioms and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron.

The [finite checks](checks/chords.py) use rational arithmetic for the triangle and integer tests for chamber incidences and positive definiteness. The latter separate common values across copies from deviations summing to zero across copies. They test the variance bound by fraction-free elimination, fixing one spine value in the common part to remove constants. The supplementary path eigenvector probes use floating point.
