# Rooted tests for quasirandom graphs via paths, parallel routes and a local gap

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/RootTest/comparator.json) · [Credits](CREDITS.md)

[Chung, Graham and Wilson](../../../questions/chung1989.2.json) ask which labelled copy counts force quasirandomness when distinguished vertices have prescribed images. The expectation per ordered root tuple in Section 1 of the manuscript matches their examples. Using the total expectation at each tuple makes the hypothesis impossible for nonempty root sets.

For independent roots, a forest forces exactly when a component contains two roots. Two roots on a cycle suffice. For paths of two lengths in parallel, the test forces if the lengths have equal parity or the shorter paths are at least as numerous. Consecutive lengths admit counterexamples when there are at least twice as many long paths as short ones. In particular the paths of lengths 2, 3 and 3 defeat the test.

If some pair of roots shares a neighbor, the centered four-cycle density has an explicit positive gap at nonconstant solutions. A finite graph search can therefore certify every positive instance in this class. The search gives no general negative stopping rule. The structural classification remains open.

Lean checks the algebra of gluing, the operator kernel identity, finite row uniqueness, polynomial cancellation, normalization and numerical steps for the certificate. The graphon applications, including the estimates leading to the gap, are manuscript arguments. Expert review remains open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/roots.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The exact arithmetic tests compare gluing with direct four-cycle counts on labelled graphs through order four, integrate a finite graph sample over latent vertex types, enumerate path interiors and check brackets for the cancellation roots.

For a fresh build, extract [the source archive](submission.zip) into an empty directory and run `lake build` there. In this package run `python3 -B checks/replay.py /path/to/extracted/project` for the axiom audit and comparison of fresh exports with Lean, Nanoda and verified Con-Ron.
