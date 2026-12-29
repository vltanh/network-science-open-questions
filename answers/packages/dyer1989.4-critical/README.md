# Uniqueness and peeling in random 3-Partition at quadratic targets

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Critical/comparator.json) · [Credits](CREDITS.md)

[Dyer and Frieze](../../../questions/dyer1989.4.json) ask for the probability of a unique indexed solution and of success by repeatedly removing forced triples. Each hidden row is independently uniform over ordered nonnegative triples of sum $B$. Assume $B/m^2\to c>0$.

Write $X$ for the number of pairs of equal entries in different rows. It has limiting law $\operatorname{Pois}(6/c)$. The draft gives the following sufficient conditions, with $c_-$ and $c_+$ defined exactly in the [paper](docs/paper.pdf).

| Range | Conclusion with probability tending to one |
| --- | --- |
| $c<c_-\approx0.544407$ | There are exponentially many solutions. |
| $c>c_+\approx0.830381$ | All solutions arise by equal-value swaps. The count is $2^X$. |
| $c\ge231/200$ | Peeling leaves exactly the $2X$ rows involved in the swaps. |

Thus uniqueness tends to $\exp(-6/c)$ for $c>c_+$ and success to the same value for $c\ge231/200$. Under uniform sampling of distinct solvable indexed words the corresponding limits are $\exp(-3/c)$. The fixed-ratio gaps for the planted model are $[c_-,c_+]$ for uniqueness and $[c_-,231/200)$ for peeling. A possible route is to bound long deletion cascades in the presence of arithmetic dependencies.

The [Lean correspondence](docs/alignment.md) covers the numbered lemmas. The limit laws, volume argument and passage from the branching calculation to the algorithm are manuscript proofs. Expert review remains open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/critical.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [script](checks/critical.py) checks indexed examples and collision probabilities, compares cycle Gram determinants with spanning tree counts, and certifies contraction by integer arithmetic. Floating-point arithmetic only displays approximations to the constants.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this package for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
