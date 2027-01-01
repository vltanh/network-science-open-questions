# Linear targets for 3-Partition with distinct integers

[Hexagon preprint](https://hexagonmath.org/abs/2701.00626v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00626v1) · [AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Triples/comparator.json) · [Credits](CREDITS.md)

[Dyer and Frieze](../../../questions/dyer1989.3.json) ask whether the target for $m$ triples can be bounded by $m^{2+\varepsilon}$ while retaining NP-hardness. With repetitions a linear decision bound follows from [Yu](https://doi.org/10.6100/IR461119). For distinct entries in $(T/4,T/2)$ the manuscript gives strong NP-completeness at every fixed rational ratio $T/m>18$. At $T=18m$ validity requires odd $m$ and forces a solvable consecutive interval.

## Target sizes

The list has length $3m$ and total $mT$. There exists a valid distinct list at $(m,T)$ exactly when $T+3(T\bmod 4)\ge18m+6$, and in that case a solvable example exists. This does not decide arbitrary inputs at that target.

| Restriction | Counting unordered partitions of indices |
| --- | --- |
| $T=cm$ for fixed rational $c>18$ | The matching count is the quotient of the answers for lists with the same middle and different ends. This gives $\#\mathrm P$-completeness under nonadaptive polynomial-time Turing reductions. |
| $T=cm$ for fixed rational $c>24$ | Consecutive low pairs force the middle partition. Counting is parsimoniously $\#\mathrm P$-complete and search is ASP-complete. |
| $m=T^h$ for fixed positive integer $h$, with repetitions allowed | The auxiliary choices multiply every source count by $(p!)^2$ for a known padding size $p$. |

The conclusions for distinct entries apply to polynomially bounded targets computable in polynomial time from unary $m$ and eventually at least $18m+m^\delta$ or $24m+m^\delta$, respectively, for a fixed $\delta>0$. The bijection statement leaves open ratios between $18$ and $24$, including $24$.

The [Lean project](lean/) proves the finite packing, partition and matching statements, including the exact equivalences and count identities. The [doubling search](lean/Triples/Orders.lean) finds the first successful order and the proof bounds it by a polynomial in the source target. [MIT Hardness Group, Demaine, Hall and Li](https://doi.org/10.4230/LIPIcs.FUN.2024.24) supply the source hardness. Input preprocessing, running time and the complexity classifications are manuscript arguments. Expert review is open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/padding.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Exact tests](checks/padding.py) count partitions by choosing the block of the least unused index. They compare matching and partition counts, test the normalization divisor, check possible partners near the interval boundaries, and verify the target criterion and the multiplicity for repeated entries.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this package for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
