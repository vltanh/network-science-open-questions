# Sharp orders in the irreducible trace expansion

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof scope](docs/REPORT.md) · [Challenge](lean/palomar/TraceOrders/Challenge.lean) · [Comparator](lean/palomar/TraceOrders/comparator.json)

For $d\ge2$ independent uniform permutations and $q=2d-1$, [Friedman's question](../../../questions/friedman1989.3.json) asks how far the polynomial expansion of return probabilities extends. The answer depends on how the error is measured.

* With polynomial factors in the word length, the largest order of the aggregate estimate is asymptotic to $(e/4)\sqrt q\log q$. For $d\ge3$, an order $r$ works exactly when $(2i+1)^{2r}\le q^{r+i}$ for $1\le i\le d-2$. For $d=2$ the largest order is two.
* Testing each coefficient separately gives the first failure at $i=\lfloor(\sqrt q+1)/2\rfloor$.
* The literal constant allowance at index zero in the first printed error, with $0^0=1$, fails at every order. Conjugates of squares require a factor linear in the length. The manuscript gives estimates with absolute constants.

The [formal scope](docs/REPORT.md) covers the rate criterion and auxiliary bounds. The application to permutation graphs uses manuscript arguments for the trajectory expansion and the count of critical subgroups. See the [credits](CREDITS.md) for review and tools.

## Reproduction

Use the [pinned toolchain](lean/lean-toolchain), [dependencies](lean/lake-manifest.json) and Python 3.11 or later with the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/orders.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean check extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports using Lean, Nanoda and verified Con-Ron.
