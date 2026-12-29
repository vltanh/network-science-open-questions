# Evaluation of Friedman’s type sums for the irreducible trace

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/TraceSums/comparator.json) · [Credits](CREDITS.md)

For $d\ge2$ independent uniform permutations, let $q=2d-1$. The draft answers [Friedman’s question](../../../questions/friedman1991.3.json) about the polynomial sums over types and traversal multiplicities of closed irreducible walks. With the return-probability normalization, $f_0=1$ and $f_i=0$ for every $i>0$. The source defines the sums through $d-2$. The same sums converge absolutely at every fixed order. Before conversion from $q^k$ to $2dq^{k-1}$ the literal sum at order zero equals $2d/q$.

The polynomial extracted at fixed multiplicities can be nonzero only if an edge is used exactly once. Deleting this traversal leaves walks with growth strictly below $q$. The full coefficients include the effect of small regular components, with an alternating contribution from bipartite components. The manuscript gives a finite recurrence for the limits along each parity.

[Lean](docs/alignment.md) verifies the finite-state survival estimates, growth and summation bounds, polynomial identification from the scaled limits and normalization. The trajectory expansion, analytic extraction, component count, spectral estimates and proof of the scaled limits are manuscript arguments.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/trace.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract the [archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [finite checks](checks/trace.py) compare trajectories with direct permutation enumeration and verify the component recurrences and first parity terms. Use `python3 -B checks/trace.py --degree 6 --order 10` to display the normalized type polynomials and the limits of the full trace coefficients for degree six through order ten.
