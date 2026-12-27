# Balanced blocks from signed circulation spaces

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/BalancedBlocks/Challenge.lean) · [Comparator](lean/palomar/BalancedBlocks/comparator.json)

A graph is balanced if, for every edge, the simple random walk takes the same expected time to travel from one endpoint to the other and back. [Göbel and Jagers](../../../questions/gobel1974.1.json) ask for a characterization of balanced blocks. The [draft](docs/paper.pdf#page=5) gives a construction at each cycle rank $g=|E|-|V|+1$.

For $g\ge2$, suppress the chains of degree-two vertices. There are finitely many possible cores, each with at most $3g-3$ edges. A series class consists of the edges used by exactly the same circulations. For each core, the draft determines at most one ratio of the total path lengths in the different classes. When a ratio is admissible, take any positive integer multiple of its primitive vector. Within each class, split the total arbitrarily into positive path lengths for its edges. Keep simple blocks. Cycles supply rank one. The single edge supplies rank zero if included in the block convention.

For example, the [block on p. 336](https://doi.org/10.1016/0304-4149(74)90001-5) reduces to a triangle with multiplicities $2,2,1$. Its class sizes are proportional to $(2,2,2,2,1)$. On a four-cycle with alternating doubled and single edges, the singles belong to one class. Give each of the doubled edges length $2q$ and split $q$ between the singles. These are exactly the balanced subdivisions of that core.

The [wheel obstruction](docs/paper.pdf#page=7) goes in the opposite direction. A wheel with at least four rim vertices admits no balanced subdivision. A recurrence for the response to a rim edge precludes a rational ratio of rim and spoke lengths.

The [Lean statements](lean/palomar/BalancedBlocks/Challenge.lean) concern connected networks expressed by endpoint maps. They include the walk recursion, finite family of signed templates, size criterion, classification and wheel obstruction. The [report](docs/REPORT.md) distinguishes the formal results from the manuscript arguments about expectations, algorithms, cores and subdivisions.

## Reproduction

Use the pinned [toolchain](lean/lean-toolchain) and [dependencies](lean/lake-manifest.json). The standalone examples require Python 3.11 or later and the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/balance.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract [the Lean archive](submission.zip) into an empty directory. Run `lake build` there, then `python3 -B checks/replay.py /path/to/extracted/project` from this package. The script runs the axiom audit and compares fresh exports with Lean, Nanoda and verified Con-Ron. See [CREDITS.md](CREDITS.md) for sources and review.
