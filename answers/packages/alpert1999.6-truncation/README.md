# When do Laplacian coordinates suffice for graph partitioning?

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Credits](CREDITS.md)

[Alpert, Kahng and Yao, Section 6](https://vlsicad.ucsd.edu/Publications/Journals/j37.pdf#page=22) ask how accurately an optimal vector partition using the first $d$ Laplacian eigenvectors solves the original graph problem.

For max-sum at shift $H=\lambda_n$, the last column is zero. Retaining $n-1$ modes including the constant is exact. At $d=n-2$ even the best vector optimum can have unbounded ratio on weighted bisections at a fixed even order. On simple graphs the ratio can grow as $\sqrt n$, with a tree example giving $q+2$ at $n=2(400q^3+1)$. For min-sum the weighted obstruction persists at $d=n-1$.

For a specific graph, fill the omitted eigenvalues by lower and upper bounds. The resulting optimum costs enclose the true optimum. A narrow interval certifies quality, even when many coordinates remain uncomputed. The manuscript gives a relative bound and an exact test over compatible graph completions. The latter may require enumeration.

## Reproducible checks

Use Python 3.11 or later with NumPy, the [Lean toolchain](lean/lean-toolchain) and pinned Mathlib. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/examples.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Examples](checks/examples.py) enumerates all bisections up to reversal on small weighted instances, uses numerical eigendecomposition to compare objective values, and tests scalar bounds for the large unweighted examples with rational arithmetic.

For an isolated proof replay, unpack [the Lean archive](submission.zip) in an empty directory, run `lake build` there and run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. The replay checks shared definitions, proof dependencies and fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Only Challenge uses `sorry`.

Lean covers the numbered algebraic and profile results. The graph constructions, spectral analysis, optimization reductions and applications to graphs are manuscript arguments. Expert review is open. The [Lean sources](lean) use the [Apache 2.0 license](lean/LICENSE).
