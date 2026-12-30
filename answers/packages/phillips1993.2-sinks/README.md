# Network inhibition with terminal priorities

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Credits](CREDITS.md)

[Phillips, Section 7](https://doi.org/10.1145/167088.167286) asks how to allocate a budget for edge damage when sinks have different values or lexicographic priorities. The attack precedes routing. Spends may be fractional and affect every subsequent feasible flow.

The draft gives an exact price assignment and budget search on general graphs. It treats linear sink values, fixed priority lists and lexicographic sharing of increasingly sorted normalized deliveries. For a fixed number of terminals and fixed orientable genus, given a cellular embedding, the search is pseudopolynomial. The scalar case admits a fully polynomial approximation scheme that respects the budget. At bounded treewidth the scalar algorithm permits unboundedly many sinks. Exact optimization of total flow is already weakly NP-hard on a subdivided star with several sinks.

For an optimal price extension of minimal support, the signed price differences give a circulation on the dual graph. Terminal paths and additional cycle equations limit the dimension of its supported circulation space. This bounds the number of constant-jump chains. The algorithm can search for replacements separately because summing signed contributions preserves the equations and aggregating expenditures never increases total cost.

## Reproducible checks

Use Python 3.11 or later, the [Lean toolchain](lean/lean-toolchain) and pinned Mathlib. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/examples.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Examples](checks/examples.py) uses exact rational arithmetic. It compares binary cuts, price extensions, priority and sharing objectives, and checks divisible spending on an integer and a half-unit grid. Plane and torus instances exercise extraction of chains from a minimizing field, independent walk tables for that list, exact and rounded recovery, protected arcs, indivisible deletions and canceling traversals. The script uses a witness list from enumeration of price assignments and tests the walk recurrences on it. It does not enumerate every proposed list.

For an isolated replay, unpack [the Lean archive](submission.zip) into an empty directory, build there with `lake build`, and run `python3 -B checks/replay.py /path/to/extracted/project` from this package. The replay checks definitions, proof dependencies and fresh exports with Lean, Nanoda and verified Con-Ron. Only Challenge uses `sorry`.

The numbered results include the support rank theorem and budget recovery for overlapping traversals. Graph and surface constructions, the reductions to these finite results, algorithmic correctness and running times are manuscript arguments. Expert review is open. The [Lean sources](lean) use the [Apache 2.0 license](lean/LICENSE).
