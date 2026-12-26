# Finite savings in Turán systems of triples

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof correspondence](docs/REPORT.md) · [Challenge](lean/palomar/TuranTriples/Challenge.lean) · [Comparator](lean/palomar/TuranTriples/comparator.json)

Write $T(n,k,3)$ for the least size of a family of triples such that every $k$-set contains a member. The [published bound of Bluskov, de Heer and Sidorenko](https://doi.org/10.1002/jgt.23021) compares $T(n,5,3)$ to Goodman’s minimum $M(n)$ for monochromatic triangles. The finite construction gives

$$
T(n,5,3)<M(n)
$$

for every even $n\ge4\,210\,000$ and every odd $n\ge5\,000\,001$. In particular, the even orders in this range admit smaller systems than taking every triple in each half of a balanced partition. Theorem 1 gives the savings by order.

The colouring uses the principle of [Ma and Zhao](../../literature--turan1941.3--triples.json). On a pair of classes with variable colours, matching groups of labels determine the blue pairs. The independent label construction gives the all-order estimates

$$
T(n,5,3)\le(1/4-\delta_5)\binom n3,\qquad
T(n,k,3)\le\frac{4-8\delta_6/5}{(k-1)^2}\binom n3\quad(k\ge5)
$$

with $\delta_5>2.8\cdot10^{-13}$ and $\delta_6>4.2\cdot10^{-14}$. The direct comparisons in §5 concern the parameter choice in equation (3) of their preprint. The exact minima in [Turán’s problem](../../../questions/turan1941.3.json) remain open in general.

## Reproduce the checks

From this directory, with Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/arithmetic.py
(cd lean && lake build)
python3 checks/replay.py
```

[Arithmetic checks](checks/arithmetic.py) use integer counts of class patterns, exact fractions and finite tests at group boundaries. The [Lean solution](lean/palomar/TuranTriples/Solution.lean) proves the bounds for all stated orders without assuming the Python results. [Replay](checks/replay.py) audits the project and compares independent exports with Lean, Nanoda and verified Con-Ron. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [archive](submission.zip) contains the [Lean project](lean/) at its root with [pinned dependencies](lean/lake-manifest.json). See [credits](CREDITS.md) for the roles in the research and verification.
