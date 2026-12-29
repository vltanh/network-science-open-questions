# Sampled terminal flows in regular graphs of small bisection width

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Flow checks](checks/flow.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/TerminalFlow/comparator.json) · [Credits](CREDITS.md)

[Bui et al.’s running-time question](../../../questions/bui1987.1.json) concerns the upper bound found by a random sample of flow problems. Fix $d\ge3$ and $r=\lceil d/2\rceil$. For the uniform simple labelled $d$-regular graph on $2n$ vertices conditional on minimum width $b=o(n^{1-1/r})$, the proposed procedure finds a minimum bisection with probability tending to one. Expected running time is $O_d(n\log(2+b))$, averaging over the graph and the procedure.

A preliminary linear scan estimates an appropriate dyadic scale without a width input. The flow calls use independent uniform pairs with a stopping rule and a threshold of one quarter of the votes. The residual argument bounds the number of blocking phases for Dinitz's algorithm. Section 4 gives a separate linear-time recovery argument using connected local moves.

## Scope

The full balls prescribed on pages 183 and 184 of the paper can intersect even across the true bisection. This happens with high probability at scale proportional to $b$ when $b/n^{2/3}\to\infty$ in the allowed range. A shared vertex would have to be in both terminals. The proposed procedure assigns shared vertices by distance, breaking ties by seed order. For disjoint balls it uses the printed contraction.

The timing result concerns the sampled upper bound. It excludes all-pairs verification and does not give a lower-bound certificate. The proposed bound on the search time of an individual augmentation remains open.

## Reproducibility

Run from this directory using Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/flow.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The finite checks compare contracted flows with exhaustive cuts on switched cliques, including intersecting balls. They verify rising shortest distances between blocking phases and the votes on seeded regular examples with supplied provisional splits and radii. They do not implement the scale estimator or measure asymptotic runtimes.

To test the [archive](submission.zip), extract it into an empty directory, run `lake build` there and then run `python3 -B checks/replay.py /path/to/extracted/project` here. The checks use Lean, Nanoda and verified Con-Ron. The numbered statements concern finite estimates for the scale scan, residual capacities, distance ranges and votes. The probability and end-to-end running-time arguments are in the manuscript.
