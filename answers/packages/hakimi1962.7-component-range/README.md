# Component counts for prescribed multigraph degrees

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/ComponentRange/Challenge.lean) · [Comparator](lean/palomar/ComponentRange/comparator.json)

For [Hakimi’s component question](../../../questions/hakimi1962.7.json), take a realizable list of positive degrees with $n$ entries and sum $2m$. Edges may be repeated and must join distinct vertices. A nonempty block is balanced if its sum is even and no entry exceeds the sum of the rest.

The attainable counts form the interval from $\max(1,n-m)$ to the largest number of blocks in a balanced partition. [Hakimi’s switch](../../literature--hakimi1962.7--component-switch.json) gives the lower endpoint and every intermediate count. For the upper endpoint, realize the blocks of any largest balanced partition separately. Every realization on such a block is connected, since a split would give a larger partition.

## The upper endpoint

Let $P$ count the equal pairs available by pairing within each degree value. Among values of odd multiplicity, let $r$ count all values and $e$ the even ones. The upper endpoint is at most

$$
P+\min\left(\left\lfloor r/3\right\rfloor,\left\lfloor(r+e)/4\right\rfloor\right).
$$

Equality holds for $\Delta\le2\delta+1$, where $\Delta$ and $\delta$ are the largest and smallest degrees. At $\Delta=2\delta+2$, the list $(\delta,\delta,\delta,\delta,2\delta+2)$ forces one component and the bound gives two.

The [algorithms](checks/components.py) include an exact dynamic program on the distinct degrees and a reduction using exceptional values near the extremes. The decision problem for the maximum is strongly NP-complete for distinct degrees even when $\Delta/\delta\le2+\varepsilon$ for any fixed rational $\varepsilon>0$. The [correspondence](docs/REPORT.md) explains which results have Lean proofs and which are mathematical consequences in the draft.

## Reproduce the checks

From this directory, with Python 3.11 or later and the Lean toolchain in [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/components.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the files of `lean/` at its root. Extract it into an empty directory for a separate build using the [pinned dependencies](lean/lake-manifest.json). [Challenge](lean/palomar/ComponentRange/Challenge.lean) holds the statement placeholders. [Solution](lean/palomar/ComponentRange/Solution.lean) imports the proofs independently.

[Replay](checks/replay.py) audits axiom dependencies, including private helpers, then compares fresh Challenge and Solution exports from the trusted local build using Lean, Nanoda and verified Con-Ron. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

See [credits](CREDITS.md) for research and verification roles.
