# Half derivatives in the edge variable of multigraph generating functions

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/EdgeLift/comparator.json) · [Credits](CREDITS.md)

[Janson, Knuth, Łuczak and Pittel](../../../questions/janson1993.11.json) ask how fractional differentiation relates to half-integer excess and to choosing the ends of an edge. An endpoint already marks a full vertex. The Caputo half derivative acts in $x=w/2$, where $w$ counts edges.

For $v$ vertices and $n$ labelled slots let $c_{v,n}$ count partitions of the slots into $v$ blocks of size at least three. Put

$$
 f_v(x)=\sum_{n\ge0}c_{v,n}\frac{x^{n/2}}{\Gamma(1+n/2)}.
$$

The half derivative $H$ satisfies $Hf_v=vf_v+x(2x\partial_x+1)f_{v-1}$ for $v>0$, with $f_0=1$ and $f_v(0)=0$ for $v>0$. The lifted series is uniquely determined. Integer powers in $H^h f_v(w/2)$ give weights of kernels with $h$ labelled open ends, with differentiation taken before substitution. The first endpoint gives the polynomial at half-integer excess. Pairing the endpoints after the second choice recovers the usual splice factor. At the third choice a vertex can hold only free ends, a possibility missing from ordinary repeated vertex marking.

The [checks](checks/edges.py) compare labelled assignments, partitions by block size, half-integer evaluations of the excess polynomials on a test grid, exact gamma ratios and decorated-kernel marking. In the first cubic example marking gives $45/8$, and adjoining the free triple contributes another $5/24$.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. Run from this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/edges.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) in an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project`. The replay checks the axiom audit and compares Challenge and Solution with Lean, Nanoda and verified Con-Ron.

The Lean results cover the coefficient calculus. The manuscript gives the integral interpretation, graph counting and separate obstructions to the analogous vertex derivatives.
