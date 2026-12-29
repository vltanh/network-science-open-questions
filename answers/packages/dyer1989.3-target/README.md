# Linear targets for 3-Partition with distinct integers

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Triples/comparator.json) · [Credits](CREDITS.md)

[Dyer and Frieze](../../../questions/dyer1989.3.json) ask whether 3-Partition is NP-hard with target at most $m^{2+\varepsilon}$ for $m$ triples. The draft gives NP-completeness at target $B'=84m$, even with distinct entries in $(B'/4,B'/2)$. The reduction preserves the solutions as unordered partitions of indices. The same target restriction gives $\#\mathrm P$-completeness for counting and ASP-completeness for search. With repetitions, decision is NP-complete under $m=(B')^d$ for any fixed integer $d\ge1$.

Residues separate the input from the padding. A padding triple has coordinates $x,y,z$ satisfying $x+y=2z$. Its charge $x^2+y^2-2z^2$ is nonnegative and vanishes only at $x=y=z$. Since the charges of all items sum to zero, every solution uses only equal-coordinate triples.

Lean proves the bijection, the fixed-target equivalence with repetitions, and the size, sum and range calculations. The complexity deductions and the use of the [published source problem](https://doi.org/10.4230/LIPIcs.FUN.2024.24) are manuscript arguments. Expert review remains open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/padding.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The script counts indexed partitions by choosing the block containing the least remaining index. It compares the counts before and after padding, checks the multiplicity with repeated entries, and tests the strict interval and residue conditions.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this package for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
