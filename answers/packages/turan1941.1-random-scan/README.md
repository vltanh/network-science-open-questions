# A random scan for diagonal Ramsey lower bounds

[Research draft](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof correspondence](docs/REPORT.md) · [Challenge](lean/palomar/RamseyScan/Challenge.lean) · [Comparator](lean/palomar/RamseyScan/comparator.json)

The [diagonal Ramsey question](../../../questions/turan1941.1.json) asks for the largest clique size guaranteed in a graph or its complement. Write $\log_j$ for the $j$-fold iterated natural logarithm. The draft gives the lower bound

$$
R(k,k)>\frac{\sqrt 2}{e}\,2^{k/2}\left(k+\frac12\log k+\log_4 k+\frac12\log(2\pi)-2-o(1)\right).
$$

The gain over [Gu’s preprint, Theorem 1.1](https://doi.org/10.5281/zenodo.25225793) is unbounded on the scale $2^{k/2}$. The leading constant is [Spencer’s](https://doi.org/10.1016/0097-3165(75)90071-0). Theorem 2 gives a bound for $R(k,k+a)$ at every fixed integer $a\ge0$. The exact diagonal numbers remain open in general.

Visit the pairs in random order up to a cutoff. Reverse a colour only when the move eliminates a forbidden clique and creates none. Every survivor yields a finite collection of earlier causes. At early times, a tree of local queries estimates the probability of a blocked visit. Counting late causes requires controlling cliques that share almost all their vertices.

**Proof scope.** The [Lean project](lean/) proves the finite scan criterion, the extraction of the causes, bounds on intersections and avoidance, and the analytic decay of the tree sum. The asymptotic deductions use the explicit weighted counting estimates `Enumeration` and `GrowthEnumeration` in [Bounds](lean/RamseyScan/Bounds.lean). Their proofs are in §§3 to 7 of the draft. The asymptotic Ramsey bounds have the status of manuscript claims.

## Reproduce the checks

From this directory, with Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/finite.py
(cd lean && lake build)
python3 checks/replay.py
```

The [finite checks](checks/finite.py) cover small graph traces, a repeated cause, the weighted example in §6 and exact success probabilities on five vertices. [Replay](checks/replay.py) runs the [axiom audit](lean/scripts/Audit.lean) and compares independent exports of the Challenge and [Solution](lean/palomar/RamseyScan/Solution.lean) with Lean, Nanoda and verified Con-Ron. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [archive](submission.zip) has the Lean project at its root. See [metadata](lean/palomar/RamseyScan/formalization.yaml) for the alignment of the statements and [credits](CREDITS.md) for the roles in the work.
