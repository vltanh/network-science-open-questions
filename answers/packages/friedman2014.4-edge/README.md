# The square-root terms in Hashimoto traces of random covers

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof scope](docs/REPORT.md) · [Challenge](lean/palomar/HashimotoEdge/Challenge.lean) · [Comparator](lean/palomar/HashimotoEdge/comparator.json)

[Friedman and Kohler's question](../../../questions/friedman2014.4.json) concerns the real square-root terms in the reciprocal sheet expansion of the expected nonbacktracking trace. For a regular base of degree $d\ge3$, put $q=d-1$. The draft gives both parity polynomials by principal parts at $z=\pm1/\sqrt q$, with effective series for the coefficients.

The proposed cutoff is the first order of a core with a free dart and nonbacktracking radius at least $\sqrt q$. Through this order the extraction includes all phases of modulus $\sqrt q$ and all larger bases. Beyond it, the proposed obstruction uses infinitely many real poles. In the absence of adjacency eigenvalues $\pm2\sqrt q$, the leading even coefficient counts cubic unicellular maps. The odd coefficient uses a convergent sum of odd traces and a matching correction. The model includes half-loops on both sheet parities.

Lean checks the numbered results. The [report](docs/REPORT.md) gives their hypotheses and identifies the manuscript arguments. The [credits](CREDITS.md) describe sources, review and tools.

## Reproduction

Use Python 3.11 or later with its standard library and the [Lean toolchain](lean/lean-toolchain) with its [pinned dependencies](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
python3 -B checks/first.py
python3 -B checks/degree_two.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [submission.zip](submission.zip) into an empty directory and run `lake build` there. From the answer package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the library and compare fresh exports using Lean, Nanoda and verified Con-Ron.
