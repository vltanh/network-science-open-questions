# Simple-path minors and the rank across a separator

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/PathMinors/Challenge.lean) · [Comparator](lean/palomar/PathMinors/comparator.json)

[Chaiken’s question](../../../questions/chaiken1982.1.json) concerns the finite matrix that sums the weights of directed paths with no repeated vertex. Its diagonal is one. In a graph with cycles a path across a separator can depend on which vertices it visited before the crossing.

Choose any acyclic set of marked arcs. A [diagram](docs/paper.pdf#page=1) consists of disjoint marked chains from the row set, each continued by a terminal list. A nonempty list beginning with an unmarked arc is a simple path. A marked first step requires exactly one return to the starting vertex and gives a minus sign. Within a list the vertices after its start are distinct. Different terminal lists may intersect. Sum the products of the weights with these signs and the sign of the endpoint matching.

* Marking every arc of an acyclic graph leaves just the disjoint linkings.
* On a directed circuit of weight $Q$, cut the departure from any selected target. A minor of order $r>0$ equals $(1-Q)^{r-1}$ times the signed disjoint linking sum on this line. In particular the full determinant is $(1-Q)^{n-1}$.
* Across a separator of size two a submatrix can equal $2H$ for any rectangular matrix $H$ over a commutative ring. Even unweighted graphs give unbounded rank over the rationals. A [unit determinant example](docs/paper.pdf#page=4) with no linking works over every field.

The separator examples contradict the proposed factorization for this finite matrix on [p. 328](https://doi.org/10.1137/0603033). Walk matrices and the representability of gammoids are separate issues.

## Reproduction

Use the pinned [Lean toolchain](lean/lean-toolchain), [dependency manifest](lean/lake-manifest.json) and Python 3.10 or later.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/diagrams.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [enumerator](checks/diagrams.py) computes simple paths, terminal lists and disjoint linkings independently. It tests orders of endpoints, overlap, empty sets, loops, vanishing circuit factors, signed and rational weights, and separator examples including reduction modulo six.

For a clean check, extract [the Lean archive](submission.zip) into an empty directory and run `lake build` there. From the answer package run `python3 -B checks/replay.py /path/to/extracted/project`. The [replay](checks/replay.py) audits declarations and checks the export with Lean, Nanoda and verified Con-Ron. See [CREDITS.md](CREDITS.md) for sources and review.
