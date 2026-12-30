# Grid area from layouts of parts and the treewidth of their quotient

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Credits](CREDITS.md)

[Bhatt and Leighton](https://doi.org/10.1016/0022-0000(84)90071-0) ask how much grid area a planar graph can require. Wires may cross at right angles. They cannot overlap along a segment or run through a nonincident vertex.

For a maximum-degree-four graph partitioned into $q$ parts, let $a_i$ be the given layout areas and $b_i$ the numbers of ends of edges to other parts. If the simple quotient has treewidth less than $r$, the draft gives a square layout with area

$$O\left(\sum_i a_i + r\log(2q)\sum_i b_i^2\right).$$

The proof opens all remaining edges at the chosen separator, even those whose ends stay in the same child. It pays a part's reserve only at deactivation. The area estimate balances the weight of the parts and, when large, the number of inherited contacts.

For planar inputs with bounded quotient treewidth and $\sum_i(a_i+b_i^2)=O(N)$ the resulting order $N\log(2q)$ is attained by trees of meshes with arbitrary terminal mesh side. The unrestricted planar question remains between orders $N\log N$ and $N\log^2 N$.

## Reproducible checks

Use Python 3.11 or later, the [Lean toolchain](lean/lean-toolchain) and pinned Mathlib. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/examples.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Examples](checks/examples.py) checks the signs, area margins, integer wiring in the common routing band, mesh track erasure under arbitrary bijections and geometric level estimates. It uses exact integer and rational arithmetic with reproducible choices. It tests local pieces of the layout construction.

For an isolated replay, extract [the Lean archive](submission.zip) in an empty directory, run `lake build` there, and run `python3 -B checks/replay.py /path/to/extracted/project` from this package. The replay checks definitions, proof dependencies and fresh exports with Lean, Nanoda and verified Con-Ron. Only Challenge uses `sorry`.

Lean proves the finite balance, recursive rectangle dissection and level estimates. The graph reductions, grid construction and spread argument are manuscript proofs. Expert review remains open. The [Lean sources](lean) use the [Apache 2.0 license](lean/LICENSE).
