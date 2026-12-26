# Checkerboard switches with forbidden cells

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/Checkerboards/Challenge.lean) · [Comparator](lean/palomar/Checkerboards/comparator.json)

[Artzy-Randrup and Stone’s conjecture](../../../questions/artzy-randrup2005.1.json) counts legal switches of two rows and two columns in a binary matrix. Each checkerboard is a directed four-cycle if a one orients its edge from row to column and a zero reverses it. [Moon and Moser, Theorem 1](https://doi.org/10.4153/CMB-1962-002-0), give the exact rectangular maximum $f(m)f(n)$, where $f(t)=\lfloor t^2/4\rfloor$. The [literature record](../../literature--artzy-randrup2005.1--directed-four-cycles.json) explains the correction for odd orders.

## When loops are forbidden

In an $N\times N$ network without self-loops, a legal rectangle avoids the diagonal. The largest number of switches is $f(N)f(N-2)$ for $N\ge4$. Use a balanced division of the vertices and put ones exactly across the division. Both directions of each crossing edge occur.

The [draft](docs/paper.pdf) gives a bound for arbitrary forbidden cells, the equality conditions, and an edit estimate in the unrestricted model. The gap between the two largest unrestricted counts in a square matrix is $\lfloor N/2\rfloor^2$. The treatment of holding probabilities distinguishes the proposal sets and compares spectral gaps within a connected component.

## Reproduce the checks

From this directory, with Python 3.11 or later and the Lean toolchain in [lean-toolchain](lean/lean-toolchain), run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/rectangles.py
(cd lean && lake build)
python3 checks/replay.py
```

The [archive](submission.zip) contains the files of `lean/` at its root. Extract it into an empty directory to build it separately. Lake uses the dependencies pinned in [the manifest](lean/lake-manifest.json). [Challenge](lean/palomar/Checkerboards/Challenge.lean) contains statement placeholders. [Solution](lean/palomar/Checkerboards/Solution.lean) imports the proofs independently.

[Replay](checks/replay.py) audits axiom dependencies, including private helpers, then compares fresh exports of Challenge and Solution from a trusted local build using Lean, Nanoda and verified Con-Ron. It permits `propext`, `Classical.choice` and `Quot.sound`. The [correspondence](docs/REPORT.md) identifies the formal results and the arguments in the manuscript.

See [credits](CREDITS.md) for research and verification roles.
