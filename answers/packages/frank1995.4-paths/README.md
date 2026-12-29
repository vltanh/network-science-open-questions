# Raising vertex connectivity with short paths

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/PathCover/comparator.json) · [Credits](CREDITS.md)

[Frank and Jordán](../../../questions/frank1995.4.json) ask for a direct proof of their Corollary 4.8. For a $\kappa$-connected graph on $n\ge\kappa+2$ vertices, new edges forming vertex-disjoint paths can raise connectivity by one. Each path can have at most $n-\kappa$ vertices. The join of a clique of size $\kappa$ and an independent set of size $n-\kappa$ forces equality.

Hall's marriage theorem gives a permutation hitting a cross-free family of ordered separation pairs. The [Frank and Végh switches](https://doi.org/10.1016/j.disopt.2008.03.002) extend coverage to the full family. After pruning, a witness shore decreases strictly along each walk without immediate reversals.

Lean proves existence and the path size bound. The sharpness example is in the manuscript. The [minimum-cardinality conjecture](../../../questions/frank1995.3.json) remains a separate problem. Expert review is open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/paths.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The check constructs the matching, suppresses rectangle nodes, performs improving switches and prunes by testing vertex deletions. It exhausts loopless labelled graphs through order five and loopless directed graphs through order four. Seeded samples and the sharpness family extend through order eight.

For an isolated replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the axioms and check the comparator with Lean, Nanoda and verified Con-Ron.
