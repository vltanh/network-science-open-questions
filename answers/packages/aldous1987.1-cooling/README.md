# Cut bounds for simulated annealing under decreasing temperatures

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Cooling/comparator.json) · [Credits](CREDITS.md)

[Aldous’s question](../../../questions/aldous1987.1.json) asks when a run of polynomial length finds a true minimum. The draft tests the cuts within each difference of nested sets and bounds the chance of losing progress between sets. The inverse temperature can increase at every step. On a Boolean cube these conditions certify polynomial time while every fixed temperature takes exponential time from a common adverse start.

The bound concerns the best state observed in a prescribed run from an arbitrary start. The sets and cut inequalities serve to prove the step bound. Finding them on an implicit graph may itself be difficult. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/bands.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Finite checks](checks/bands.py) use rational arithmetic for cut enumeration, killed transition products and actual failure probabilities. The script tests a negative eigenvalue, periodicity, ties, strictly decreasing temperatures, the cube bands and leakage. It uses floating point for logarithms, the drift check and the separate spanning tree calculation in Section 5.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
