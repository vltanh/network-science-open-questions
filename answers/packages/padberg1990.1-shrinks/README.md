# Flow counts and running time for the Padberg–Rinaldi minimum cut algorithm

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Shrink/comparator.json) · [Credits](CREDITS.md)

[Padberg and Rinaldi](https://doi.org/10.1007/BF01580850) ask for an expected running time below that of the Gomory–Hu algorithm under suitable assumptions. The draft uses their first random graph scenario with independent draws, including its prescribed path. The edge density $p$ is fixed and positive.

The implementation of Section 4's MIN_CUT takes $O(n^2\log n)$ expected time. The Gomory–Hu splitting algorithm takes $\Theta(n^3)$ expected time using the same flow routine with fresh explicit flows. With high probability the number of flow calls in MIN_CUT is $s-1$ or $s$, where equation (1) in the manuscript defines $s$ by a binomial average. The comparison is implementation specific.

Grouped row sums certify failure of many path tests simultaneously. A growing block absorbs singletons until the half-star tests begin to interfere. A bound on the size of competing blocks then reduces the remaining search to persistent edge inequalities.

Lean checks the numbered finite estimates. The graph algorithm, concentration and asymptotic analysis are manuscript arguments. Expert review remains open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/shrink.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The finite checks use direct cut enumeration, single-witness trials, exact transport, grouped row sums and rational factorial averages. The seeded sample illustrates the early hub tests alone. It uses discretized capacities and does not estimate the asymptotic probability.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this package for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
