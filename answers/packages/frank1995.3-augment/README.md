# Minimum vertex connectivity augmentation by disjoint paths

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/ShoreMatch/comparator.json) · [Credits](CREDITS.md)

[Frank and Jordán](../../../questions/frank1995.3.json) ask whether a linear forest can realize the minimum augmentation from $(k-1)$-connectivity to $k$-connectivity. The draft proposes a positive answer for $k\ge1$ and $n\ge k+1$ when all nonedges are available. Every augmentation dominates the added degree vector of some minimum augmentation, coordinate by coordinate. The degree bounds can be tested by a matching that assigns available vertex copies to exposed slots.

The [matching graph of Végh](https://doi.org/10.1137/100787507) encodes a family of separators. An allocation assigns their pieces to edge occurrences of the given augmentation. A maximum matching can expose a subset of the initially exposed slots, so that their labels remain within the same bounds.

Lean checks the transfer theorem for ordered clump systems. The manuscript gives the graph application via Végh's skeleton and switches, the path augmentation theorem of Frank and Jordán, and the cycle argument in their proof. Expert review remains open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/augmentation.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For simple labelled graphs through order six the test enumerates augmentations, checks connectivity by vertex deletion, tests degree dominance and finds an optimal linear forest. It constructs skeletons and computes all load vectors of labelled maximum matchings by subset recursion. These must equal the minimum augmentation degree vectors exactly. Separate examples exercise a parallel-edge switch, a path that requires replacing chords, and complete graphs missing a matching.

To verify from [the source archive](submission.zip), extract it to an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` for the axiom audit and comparison of fresh exports with Lean, Nanoda and verified Con-Ron.
