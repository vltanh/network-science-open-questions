# The lattice midpoint walk loses uniformity

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Midpoint/comparator.json) · [Credits](CREDITS.md)

[Lovász and Simonovits](../../../questions/lovasz1990.3.json) ask whether jumping halfway to a maximal feasible even displacement improves mixing. For the rule in [Section 6, item 3](https://www.renyi.hu/~miki/LovaszSimMixN16.pdf), the uniform law is stationary only when all moves hold. Choose a moving point with greatest coordinate sum. An arrival from another point would give a moving point with still greater sum at one end of the doubled displacement.

The draft gives a rounded convex example with a connected grid graph and disjoint closed classes. On an interval with $q$ interior points, the distance from any interior point to uniform on the interior after $t$ sign choices is

$$\frac{r(q-r)}{q2^t},\qquad r=2^t\bmod q.$$

The limiting distance to uniform on the full interval is $2/(q+2)$. Rounding the half distance upward instead preserves full uniformity on every lattice chord. This variant has no general speed comparison here.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/midpoint.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. The replay audits axioms and compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron.

The [finite checks](checks/midpoint.py) cover small lattice sets, the closed tip and unit descent, the adjacent law on a short interval, and exact sign counts and discrepancies including endpoint starts for a range of interval lengths.
