# Bases for the stopping operator of the random multigraph process

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/StoppingBasis/Challenge.lean) · [Comparator](lean/palomar/StoppingBasis/comparator.json)

The [question](../../../questions/janson1993.4.json) asks for bases of combinations of tree terms with known values under the stopping operator. Write $x=1-T$ and $L_nF=\Phi_n(e^U F)$. For finite sums of $w^r x^\beta$ with $r$ a nonnegative integer and $\beta$ complex, a basis of the nullspace consists of

$$
G(w^r x^\beta)\quad(r\ge1),\qquad G(x^\beta-1)\quad(\beta\ne0),
$$

where $G$ is the stopping derivative conjugated by $e^U$. Adjoining the marked columns $P_j$ with $L_nP_j=\binom nj$ gives a basis of all tests whose responses are eventually rational functions of $n$. These responses are polynomial at every positive integer. The paper gives a finite recognition procedure for rational data and treats signed powers of $w$ as well.

For series with a polynomial in $w$ at each tree degree, a triangular basis realizes every complex sequence. The sum at a given degree involves finitely many columns.

Lean proves prime identities, matrix descent, restrictions on Laurent rows and the basis and nullspace under explicit hypotheses on the columns and tests. The finite classification and verification of those hypotheses for the multigraph process are manuscript arguments.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/verify.py) cover Cayley coefficient extraction, positive and negative powers, the prime shift, Laurent division and marked columns using rational arithmetic. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
