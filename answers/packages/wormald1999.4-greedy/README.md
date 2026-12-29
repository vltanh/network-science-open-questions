# Degree-greedy independent sets at high degree

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/PivotClock/comparator.json) · [Credits](CREDITS.md)

[Wormald's question](../../../questions/wormald1999.4.json) concerns the full run of a greedy independent set algorithm on a uniform simple regular graph. The draft gives $\beta_1(d)=(\log d+O(1))/d$ for minimum residual degree, taking the graph order to infinity before the degree.

The proof bounds the output of every rule that chooses a vertex using the initial degrees and the history of all edges exposed by deletions. The rule commits to each pivot before seeing its remaining neighbours. The same estimate applies to $G(n,d/n)$. The probability of failure tends to zero uniformly over individual rules. The result gives no joint guarantee over all rules on one graph.

The analytic argument evaluates the degree generating function along characteristics. Upper and lower evaluations bound the time spent choosing unusually large or small degrees. A separate reflected system determines the limit under minimum-degree priority.

Lean covers the finite characteristic calculation, the pointwise and integrated estimates, and the deterministic clock theorem. The manuscript proves the probabilistic reduction, the construction of the required windows, the Poisson case and the uniqueness argument. The constant 1301 in the error bound is conservative. The asymptotic constant term in $d\beta_1(d)-\log d$, if it exists, remains open here. Expert review is open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/greedy.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The Python check compares exact rational drift, moment and reflection identities. It tests pivot deletion and postponement of isolated vertices on every labelled simple graph through order five. A projected Euler scheme in $\log(d^2/M)$ tracks $Y_i/M$ with a refining mesh. At mesh $1/2048$, the estimates $0.39008$ for $d=4$ and $0.35662$ for $d=5$ agree with the values in [Section 2.8.1 of the survey](https://doi.org/10.1017/CBO9780511721335.010) at their reported precision. The discretisation is a diagnostic without a certified error bound.

For an isolated replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the axioms and compare with Lean, Nanoda and verified Con-Ron.
