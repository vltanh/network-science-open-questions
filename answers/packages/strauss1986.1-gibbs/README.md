# A cumulative volume criterion for Strauss degeneracy and its query cost on graphs

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/GibbsGrid/comparator.json) · [Credits](CREDITS.md)

[Strauss's question](../../../questions/strauss1986.1.json) concerns concentration near the infimum of a potential. Put $m=-\inf U$ and $F(t)=\Pr_{\rm null}(U+m<t)$. Strauss's condition requires $-\log F(\epsilon m)=o(m)$ for each fixed $0<\epsilon<1$.

The draft gives an equivalence using positive sums of the cumulative probabilities $F(j+1)$. The reference volume $F(m/4)$ determines the stopping point. A graph example has $-\log F(m/4)=m\log 2$ and can exhibit degeneracy, propriety or neither depending on a smaller correction.

For nonpositive potentials a grid with $O(m)$ exact volume queries suffices. A deterministic rule with only $o(m)$ queries can receive identical answers on degenerate and proper sequences, even when the potential increases weakly with the graph's edge count. The complexity bound concerns access by threshold queries. It gives no bound on the cost of evaluating each volume.

Lean proves the asymptotic criterion for probability laws of the gap and the finite threshold obstruction. The conversion to graph sequences, the deterministic adaptive lower bound and the examples are manuscript arguments.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain. Run from this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/volume.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

To replay from the [archive](submission.zip), extract its contents into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. The replay compares the Lean exports and runs Lean, Nanoda and verified Con-Ron. The [numerical checks](checks/volume.py) exercise atoms at integer thresholds, empty sublevels, small reference probability, binomial weights and adaptive query transcripts.
