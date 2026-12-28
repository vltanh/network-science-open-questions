# Joint laws of excess and deficiency in supercritical random multigraphs

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/DenseMoments/Challenge.lean) · [Comparator](lean/palomar/DenseMoments/comparator.json)

The [question](../../../questions/janson1993.6.json) asks about the joint distribution of excess $R$ and deficiency $D$ beyond the critical range in the random multigraph process. With $I$ tree components, $W$ vertices outside the kernel and $m$ sampled edges on $n$ vertices, we have

$$
 R=m-n+I,\qquad D=2R-n+W.
$$

At bounded mean degree $c=2m/n$ separated above one, equation (4) gives a local normal law. As $c\to\infty$ at any rate, $(I,W)$ approaches a product of Poisson distributions in total variation. The parameters are $nu,nw$ from equation (2). The mean errors in the original formulas for $R,D$ are $O(ce^{-c})$ and $O(c^3e^{-c})$, respectively.

Lean proves parameter and determinant identities, moment comparison inequalities, a Fourier integral limit and the transfer from local estimates to total variation. The graph counts, probability estimates and application of these lemmas are manuscript arguments.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/verify.py) compare the joint law with direct enumeration, check the pendant tree expansion and evaluate distances to the product Poisson law. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
