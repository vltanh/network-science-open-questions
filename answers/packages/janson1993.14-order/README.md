# Strict decrease of the top-line probability in a random multigraph process

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/TopOrder/Challenge.lean) · [Comparator](lean/palomar/TopOrder/comparator.json)

Add edges with independent uniform endpoints to $n$ isolated vertices, allowing loops and repeated edges. Write $p_n$ for the probability that at all times at most one component has more edges than vertices. The draft proves $p_i>p_j$ for every $1\le i<j$, answering [the monotonicity question](../../../questions/janson1993.14.json) of [Janson, Knuth, Łuczak and Pittel](https://doi.org/10.1002/rsa.3240040303).

At fixed excess $r$, a factorial scaling makes the unrestricted kernel weights log concave. Bounds for their adjacent ratios show that the fraction of weight lost to a forbidden transition increases with the kernel size. Dividing the surviving and unrestricted weights by the total multigraph weight gives rows $H_r,E_r$. The resulting determinant satisfies

$$
0<D_r(i,j)=H_{r,i}E_{r,j}-E_{r,i}H_{r,j}<D_{r+1}(i,j)<p_i-p_j
$$

for $r\ge2$, $j\le2r$. Its error is $O_{i,j}(r^2(1-1/j)^{2r})$. For example $D_2(1,2)=3/128$ and $p_1-p_2=5/144$.

Lean proves the numbered statements, including the determinant bound under explicit recurrence, loss and limit hypotheses. The manuscript derives these hypotheses for the graph process, using exact polynomial sign tests. The interpretation of the series and the exponential rate are manuscript arguments.

## Reproduction

Use the pinned [Lean toolchain](lean/lean-toolchain) and [dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later. The polynomial checks use SymPy 1.14.0.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/certificates.py
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [polynomial checks](checks/certificates.py) operate over the rationals on the full parameter ranges in the proof. The [finite checks](checks/verify.py) compare the determinant bounds with an independent recursion on component sizes and cycle ranks. They verify the endpoint counts, the half steps and the loss comparisons in examples.

The [replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build with Lean, Nanoda and verified Con-Ron. To replay the [archive](submission.zip), extract it into an empty directory, run Lake there and invoke the replay from this package with the directory as its argument. See the [credits](CREDITS.md) for attribution.
