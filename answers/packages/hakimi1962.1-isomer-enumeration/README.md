# Polynomial delay for prescribed-degree isomers

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/REPORT.md) · [Comparator](lean/palomar/IsomerDelay/comparator.json)

[Hakimi, §7](https://doi.org/10.1137/0110037) asks how to generate the loopless multigraphs of a given degree list. The draft gives polynomial delay for binary degrees up to isomorphism, with optional vertex colours and optional connectivity. The space bound is linear in the number of outputs times a polynomial in the input length, plus polynomial startup space. On labelled vertices the algorithm uses polynomial space, even with prescribed lower bounds on edge multiplicities and connectivity tested after adding a fixed graph.

## Try the molecular example

```sh
python3 checks/isomers.py 2 2 2 3 3
python3 checks/isomers.py 2 2 2 3 3 --species O O O N N --allow-disconnected
python3 checks/isomers.py 2 2 2 3 3 --labelled
```

Each line gives the upper triangle in lexicographic order on pairs of positions. Vertices with equal degrees and equal species may be permuted unless labels are requested. The first command gives the five connected isomers of the degree model for $\mathrm{N}_2\mathrm{O}_3$. Bond multiplicities have no separate cap.

[Degree operations](checks/degree.py) include the labelled generator, interval test and packet path. [Permutation operations](checks/actions.py) handle decorated orbits, stabilizers, inverse edits and matching of prefix components. [The isomer generator](checks/isomers.py) constructs the tables, identifies candidates and parses earlier outputs. It streams on discovery with lazy transitions. The worst-case delay theorem uses the timed queue of Section 7. The programs illustrate the construction on small inputs. Large polynomial exponents make exhaustive use expensive.

## Reproduce the checks

From this directory, with Python 3.11 or later and the Lean toolchain selected by [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/verify.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the contents of `lean/` at its root. Extract it into an empty directory to build it separately. Lake uses the dependencies pinned in [the manifest](lean/lake-manifest.json). [Challenge](lean/palomar/IsomerDelay/Challenge.lean) contains the statement placeholders. [Solution](lean/palomar/IsomerDelay/Solution.lean) imports the proofs independently of Challenge.

[Replay](checks/replay.py) runs the axiom audit and compares fresh exports from the local build with Lean, Nanoda and verified Con-Ron. It assumes the local build is trusted. The audit includes private helpers and permits only `propext`, `Classical.choice` and `Quot.sound`. A kernel check concerns the formal statements. The [correspondence](docs/REPORT.md) explains how they relate to the mathematics.

See [credits](CREDITS.md) for research and verification roles.
