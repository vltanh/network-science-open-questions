# Combining actors in relational tables by conditional dyad comparisons

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/ActorMerge/comparator.json) · [Credits](CREDITS.md)

[Wasserman and Anderson](../../../questions/wasserman1987.6.json) ask when rows and corresponding columns can be combined. Under independence across unordered dyads, the population criterion compares whole dyad laws against each outside partner. The pair's shared observation must have a reversal-symmetric law. Stochastically equivalent actors form blocks within which the complete table law is invariant to relabelling.

[The computation](checks/actors.py) gives finite conditional comparisons for binary directed tables. In the $p_1$ model the confidence region covers sender and receiver contrasts simultaneously without estimating the nuisance effects. With restricted supports the manuscript distinguishes the identifiable projections from equality of parameters. In general independent-dyad laws only the null test at unit odds applies.

For a square Python table `x` with binary off-diagonal entries and zero-based indices, use the functions in `checks/actors.py` as follows.

~~~python
rows = bands(x)
if feasible(rows):
    compatible = feasible(rows, groups={0: "A", 1: "A"})
    small = certified(rows, 0, 1, tolerance=2)
~~~

The default includes all unordered pairs, uses risk $1/20$ and measures effects in units of $\log 2$. A group label imposes equality of effects. Compatibility means the proposed equalities have a feasible solution. Certification requires every feasible solution to meet the tolerance. When the region is empty, report model incompatibility and make no positive claims. The elimination routine uses exact rational arithmetic and is intended for small examples.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/actors.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. The replay audits axioms and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron.

The finite checks enumerate weighted directed graphs on four actors and graphs on three actors with forbidden mutual ties. They compare the exact conditional masses against the sign formula, verify the degree identities, and exercise the grid, strict feasibility and certification decisions.
