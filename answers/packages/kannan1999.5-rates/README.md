# Mixing by triangle and four-cycle reversals in tournaments

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Reversal/comparator.json) · [Credits](CREDITS.md)

[Kannan, Tetali and Vempala](../../../questions/kannan1999.5.json) ask how adding four-cycle reversals affects a half-lazy walk on labelled tournaments with specified outdegrees. Uniform choice among all legal moves can bias the target. The draft assigns fixed probabilities to triangle and four-cycle moves across the fibre and gives an exact spectral test for improvement. For algebraic probabilities the order of the total variation distance curves at all integer times is decidable by a finite calculation.

With equal reversal weights and the smallest common cap for half laziness, the added moves can speed up mixing by a factor tending to $4/3$ on products of four-label blocks. They slow mixing by order $n$ on a family with one strong component. At fixed accuracy the worst case has order $n^4\log n$. The corresponding triangle-only order $n^3\log n$ answers the worst-case part of [the related mixing question](../../../questions/kannan1999.4.json). The comparison depends on the proposal rule. The finite test can require the whole fibre. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled, and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/chains.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Finite checks](checks/chains.py) enumerate labelled tournaments through order six, using sorted score vectors as representatives under relabelling. They test four-cycle counts, square decompositions, the coupling permutations, the path encoding, rational product transition probabilities and sign moments. Determinants at integer evaluation points certify the regular order-five characteristic polynomials by interpolation. The entropy examples use floating point only as diagnostics.

For a fresh replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` for the axiom audit and fresh comparisons with Lean, Nanoda and verified Con-Ron.
