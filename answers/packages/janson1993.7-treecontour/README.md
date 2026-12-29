# Graph counts on the second sheet of the tree function

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/TreeContour/comparator.json) · [Credits](CREDITS.md)

The [tree function question](../../../questions/janson1993.7.json) asks for graph-counting contours through $1+\mu$. A dilation of the endpoint generating variable for each term of an analytic marking puts the saddles on a common circle. For mean degrees in compact subintervals of $(1,\infty)$ the contour localizes there. The application gives an expansion of the whole unicyclic fragment in total variation, including the leading error constant in the independent Poisson approximation.

The scope includes uniform simple graphs and the independent endpoint model. Section 5 explains the exponential cancellation obstacle for the separate fixed exponent integral of Janson, Knuth, Łuczak and Pittel. The analytic arguments and probability laws are manuscript proofs. Lean covers algebraic identities, derivatives and inequalities.

## Verification

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/contour.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The Python script compares exact small graph counts with the lifted coefficients for the total fragment size. The threshold, quadrature and scaled total variation diagnostics use floating point without interval guarantees. The displayed scaled remainder is $n^2/2$ times the numerical sum of absolute residuals after the first correction.

To replay from [submission.zip](submission.zip), extract the archive into an empty directory, run `lake build` there and use `python3 -B checks/replay.py /path/to/extracted/project` here. The checks use Lean, Nanoda and verified Con-Ron.
