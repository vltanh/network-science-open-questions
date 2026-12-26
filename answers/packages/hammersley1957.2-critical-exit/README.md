# Critical first exits in bond percolation

[Research draft](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof correspondence](docs/REPORT.md) · [Challenge](lean/palomar/CriticalExit/Challenge.lean) · [Comparator](lean/palomar/CriticalExit/comparator.json)

[Hammersley’s Problem 1](../../../questions/hammersley1957.2.json) concerns the expected number of distinct vertices first reached on a sphere. Write $F_r(p)$ for the supremum over starting vertices, and $c$ for the critical probability of a specified source.

At a positive threshold, $F_r(c)\ge1$ for every radius. The proof uses a bound on the *new* vertices in a ball when its center moves. It allows arbitrarily large finite lists of outgoing bonds, infinite incoming lists, directed and undirected bonds, and parallel bonds.

## When the lower limit is one

Theorem 2 gives a necessary and sufficient test using directed cut sizes in finite balls. Its inequalities are linear in the coefficients. They can involve exponentially many variables, and the criterion quantifies over arbitrarily large radii.

* At $c=0$ every response is zero. At $c=1$ equality holds exactly when there is a common radius with singleton spheres at all sources.
* Undirected quasi-transitive graphs and undirected trees fail the equality test. The simple tree bound $F_r(c)\ge1+c$ for $c>0$ is sharp.
* In graded media with finitely many strongly connected forward cone types, equality holds exactly when branches never rejoin and the weighted numbers of children follow the period rule of Theorem 8. Alternating two and eight children gives critical responses one and two on even and odd levels respectively.

The general criterion, positive threshold estimate and singleton-sphere test have Lean proofs. The structural arguments use additional mathematical proofs in the draft. The [finite checks](checks/cuts.py) compare exact probabilities with the cut formulas and test thinning, moving the center and representative examples.

## Reproduce the checks

From this directory, with Python 3.11 or later and the Lean toolchain selected by [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/cuts.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root. Extract it into an empty directory to build it separately. Lake uses the dependencies pinned in [the manifest](lean/lake-manifest.json). [Challenge](lean/palomar/CriticalExit/Challenge.lean) contains the statement placeholders. [Solution](lean/palomar/CriticalExit/Solution.lean) imports the proofs independently of Challenge.

[Replay](checks/replay.py) runs the axiom audit and compares fresh exports from the local build with Lean, Nanoda and verified Con-Ron. It assumes the local build is trusted. The audit includes private helpers and permits only `propext`, `Classical.choice` and `Quot.sound`. A kernel check concerns the formal statements. The [correspondence](docs/REPORT.md) explains how they relate to the mathematics.

See [credits](CREDITS.md) for research and verification roles.
