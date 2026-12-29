# Maximum flow with known minimum cuts

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/CutAdvice/comparator.json) · [Credits](CREDITS.md)

[Karger and Stein](https://doi.org/10.1145/234533.234534) ask how knowing global minimum cuts affects finding an undirected maximum flow for specified terminals. The draft reduces the ordinary problem to a single call given the entire family of global minima, with linear overhead. The only minimum cut isolates a vertex on a new parallel path.

A reduction on the same vertex set supplies all minimum cuts for every pair except the requested pair. It equalizes the other degrees and cancels cycles to project an arbitrary optimum. For integral capacities a threshold construction supplies every minimum cut of every pair on positive instances. With the original flow value given, this uses one valid call. Without the value the search uses a time bound on the solver and checks each answer, since excessive thresholds can produce invalid advice.

Lean checks the numbered finite statements. The graph algorithms and complexity bounds are manuscript proofs. Expert review remains open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/advice.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The diagnostics use rational capacities, exhaustive cut lists, explicit flows and direct cycle cancellation. They include a reverse-capacity obstruction to naive subtraction and an extra minimizing cut if the threshold is not shifted.

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this package for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
