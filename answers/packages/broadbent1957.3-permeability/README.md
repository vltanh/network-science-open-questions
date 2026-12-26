# What permeability reveals about self-avoiding walks

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Question](../../../questions/broadbent1957.3.json)

[Broadbent and Hammersley, p. 641](https://doi.org/10.1017/S0305004100032680), ask whether the probability of wetting only a finite set and the sphere probabilities determine the self-avoiding walk counts. In an undirected crystal the first function follows from the second by their Theorem 5. The [hidden-tip example](../broadbent1957.1-hidden-tips/docs/paper.pdf) already separates walk counts at a single source.

The manuscript considers measurements at **every vertex**, matched by a single bijection.

* In a cubic crystal the walk counts at one midpoint decode a periodic binary word that the individual measurements cannot distinguish. For a known period the decoding cutoff is sharp.
* Cubic examples of arbitrarily large girth remain indistinguishable without cut vertices.
* At any prescribed vertex connectivity there are examples with different exponential walk growth rates. They use the graph pair in [Aliste-Prieto, Crew, Spirkl and Zamora, Figure 5](https://doi.org/10.37236/10018).

**Joint** observations change the answer. Simultaneous dryness at radius one at a single known opening probability in $(0,1)$ determines all edge multiplicities of a loopless undirected multigraph. For connected labelled simple graphs of maximum degree at most $D$, the trial budget for recovery with error at most $\delta$ has order $D^2\log(n/\delta)$ in the range of Theorem 5. The lower bound applies even to recovery of the length-six walk counts with exact individual functions supplied.

Lean verifies the observation lemmas, decoding, finite graph calculations and parts of the statistical proof. The geometry, passage to infinite graphs and likelihood estimates are manuscript arguments.

## Reproduce the checks

From this directory, with Python 3.11 or later and the Lean toolchain selected by [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/permeability.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root. Extract it into an empty directory to build it separately. Lake uses the dependencies pinned in [the manifest](lean/lake-manifest.json). [Challenge](lean/palomar/Permeability/Challenge.lean) contains the statement placeholders. [Solution](lean/palomar/Permeability/Solution.lean) imports the proofs independently of Challenge.

[Replay](checks/replay.py) runs the axiom audit and compares fresh exports from the local build with Lean, Nanoda and verified Con-Ron. It assumes the local build is trusted. The audit includes private helpers and permits only `propext`, `Classical.choice` and `Quot.sound`. A kernel check concerns the formal statements. The [correspondence](docs/REPORT.md) explains how they relate to the mathematics.

See [credits](CREDITS.md) for research and verification roles.
