# Vertex connectivity and expansion of the random d-process

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/HighConnectivity/comparator.json) · [Credits](CREDITS.md)

For each fixed $d\ge3$ and $dn$ even, the draft gives an affirmative answer to [Wormald's question](../../../questions/wormald1999.20.json). Given a regular finish, the random $d$-process yields a $d$-vertex-connected graph with edge expansion bounded below by a positive constant depending only on $d$, with probability tending to one.

The joint probability of regularity and failure of either property is $o(1/\log n)$. Together with the [nonregularity estimate](https://doi.org/10.1214/25-AAP2274), this gives an unconditional probability of failure of vertex connectivity asymptotic to $(d-1)/\log n$.

The proof records first contacts with outside vertices and treats later contacts separately. A matching switching argument handles cuts with both sides linear in order. [Lean](docs/alignment.md) checks deterministic estimates and the implication from expansion and bounded-size neighborhood tests to connectivity after vertex deletion. The derivation of high probability bounds is in the manuscript.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/connectivity.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract the [archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [finite tests](checks/connectivity.py) check the prefix inequalities, the neighborhood reduction by vertex deletion and the exceptional cubic pair.
