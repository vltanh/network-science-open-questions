# When does a graph median survive an edge change?

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/MedianStability/Challenge.lean) · [Comparator](lean/palomar/MedianStability/comparator.json)

[Sabidussi’s A5 question](../../../questions/sabidussi1966.2.json) has a published negative answer by insertion. [Kishi, Fig. 2](https://doi.org/10.1007/3-540-10704-5_5) attributes a counterexample to Kajitani and Maruyama. [Koschützki et al., Fig. 5.4](https://doi.org/10.1007/978-3-540-31955-9_5) exhibit a change of unique median. The [literature record](../../literature--sabidussi1966.2--median-loss.json) gives the source locations.

## Stability and sharp losses

In a finite connected simple graph let $s(x)$ be the sum of the distances from $x$. For a vertex $x$ of eccentricity at most two, compare it to each rival $y$ by giving each vertex a vote for the nearer candidate and ignoring ties. Losing no contest is necessary and sufficient for $x$ to be a median and remain one under every incident insertion and every admissible switch. It even suffices when edges are deleted, provided the graph stays connected, every new edge meets $x$ and no distance from $x$ increases.

For a unique such median, a rival can win by $L>0$ units of distance sum only at order at least $3L+7$ for an insertion and $3L+10$ for a switch. Both bounds are attained for every positive integer $L$. At eccentricity three a unique median can win all contests strictly and lose to a third vertex after an insertion. At any eccentricity a failure under simultaneous insertions at $x$ has a single insertion witness.

## Reproduce the checks

From this directory, with Python 3.11 or later and the Lean toolchain selected by [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/distances.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root. Extract it into an empty directory to build it separately. Lake uses the dependencies pinned in [the manifest](lean/lake-manifest.json). [Challenge](lean/palomar/MedianStability/Challenge.lean) contains the statement placeholders. [Solution](lean/palomar/MedianStability/Solution.lean) imports the proofs independently of Challenge.

[Replay](checks/replay.py) runs the axiom audit and compares fresh exports from the local build with Lean, Nanoda and verified Con-Ron. It assumes the local build is trusted. The audit includes private helpers and permits only `propext`, `Classical.choice` and `Quot.sound`. A kernel check concerns the formal statements. The [correspondence](docs/REPORT.md) explains how they relate to the mathematics.

See [credits](CREDITS.md) for research and verification roles.
