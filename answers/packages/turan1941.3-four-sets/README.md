# Four-sets inside large sets in Turán’s problem

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof correspondence](docs/REPORT.md) · [Challenge](lean/palomar/FourSets/Challenge.lean) · [Comparator](lean/palomar/FourSets/comparator.json)

The minimum number of four-sets on $7m+3$ points such that every $(4m+3)$-set contains one is

$$
T(7m+3,4m+3,4)=7m+3\qquad(m\ge1).
$$

This is the exceptional family in [Sidorenko’s result](../../literature--turan1941.3--four-sets.json). With his other cases it gives the minimum for four-sets when the target size $k$ satisfies $k\le n\le7(k-1)/4$. [Turán’s finite problem](../../../questions/turan1941.3.json) remains open in general.

The draft uses a published mixed-edge transversal inequality. The Lean proofs of the lower bound and exact value are **conditional on** the explicit [`HenningYeo` hypothesis](lean/FourSets/Defs.lean). The upper construction, the four-uniform Chvátal and McDiarmid bound and the equality characterization of Henning and Löwenstein have unconditional Lean proofs.

## Why the lower bound is strict

A putative family with $7m+2$ edges needs a transversal of size at least $3m+1$. Removing stars of degree four leaves a family of maximum degree three. If $m$ stars can be removed, the remaining edges admit a choice of transversal that forces excessive degree loss on a triple. Otherwise exchanging a selected vertex with a neighbor forces a union of regular components on between ten and twelve vertices. Equality in the transversal bound would require the order to be divisible by eight.

## Reproduce the checks

From this directory, with Python 3.11 or later and the toolchain in [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) has the contents of `lean/` at its root. Extract into an empty directory for a separate build using the [pinned dependencies](lean/lake-manifest.json). The [Solution](lean/palomar/FourSets/Solution.lean) imports the proofs independently of the Challenge placeholders.

[Replay](checks/replay.py) audits axiom dependencies, including private helpers. It compares fresh Challenge and Solution exports from the trusted build using Lean, Nanoda and verified Con-Ron. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [credits](CREDITS.md) for research and verification roles.
