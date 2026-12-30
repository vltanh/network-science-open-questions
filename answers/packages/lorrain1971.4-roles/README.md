# Stable reduction of roles and positions in finite social networks

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/RoleRepair/comparator.json) · [Credits](CREDITS.md)

[Lorrain and White’s question](../../../questions/lorrain1971.4.json) concerns the instability of exact reductions under exceptional ties. The draft charges edits to an incidence tensor and a partial multiplication table, plus the information lost in reducing a repaired category. At a prescribed budget it minimizes the sum of the numbers of actor classes and relation classes.

Let $b,c$ be lower bounds on the corresponding clean class sizes. With $t$ arbitrary entry errors, $2t<\min\{b^2,c\}$ suffices to recover the assignments and reduced category. If the clean role classes have distinct tie patterns, the bound improves to $2t<\min\{b^2,c^2\}$. Both bounds are sharp for recovery of the full report. With only the generating ties measured, the criterion in Section 4 fits them before constructing products. Its error bound is $2t<\min\{b^2,bc\}$.

The [formal correspondence](docs/alignment.md) maps the numbering to Lean and describes the scope of the mathematical arguments. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/recover.py
python3 -B checks/search.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [decoder](checks/recover.py) implements the recovery algorithm under the multiplicity promise. The [reference solver](checks/search.py) exhausts repairs and reductions on tiny instances. The input table contains row-major binary tie planes and a product matrix of zero-based label indices, using `-1` for undefined. Its function `simplest(n, table, budget)` returns a dictionary of all minimizing reports and their distances. Each key gives actor assignments, label assignments, reduced planes and reduced product table. An empty dictionary means infeasibility.

For a clean replay, extract [the archive](submission.zip) in an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
