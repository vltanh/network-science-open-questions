# A subexponential test for forcible connectedness

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/ForcedGraph/Challenge.lean) · [Credits](CREDITS.md)

[Horvát and Modes, Section 3](https://doi.org/10.1088/2632-072X/abced5) ask whether one can decide in polynomial time if a graphical degree list admits a disconnected simple realization. Equivalently, can its terms be partitioned into two nonempty graphical lists?

For an explicit list of length $n$, the draft proposes a deterministic test in $2^{O(\sqrt{n\log n})}$ time and polynomial space. A sharper expression for the time is $2^{O(W+\sqrt{BW})}$, where $W=\lceil\log_2(n+1)\rceil$ and $B=\sum_v\lceil\log_2(c_v+1)\rceil$ for degree multiplicities $c_v$.

After fixing the ranks of the two parts, a parity exchange determines the intermediate degrees. The remaining decisions run along two paths. Every valid partition defines a planar graph by linking high degree sums to low degree capacities. A separator search recovers the links along with the partition.

The polynomial-time and coNP-completeness questions remain open. The [Lean library](lean/ForcedGraph) covers the numbered rank, monotonicity and packing estimates, separator equivalence and recursion budget. The algorithm, planarity argument and time and space bounds are manuscript proofs.

## Reproduction

Use Python 3.11 or later and the pinned Lean project. The [search implementation](checks/forced.py) uses the Python standard library. Supply an explicit graphical list to return a partition or `None` for forced connectedness. For example, run `python3 -B checks/forced.py 3 2 2 2 2 2 1`. Without arguments it runs the finite checks.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/forced.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

To replay from a fresh [archive](submission.zip) extraction, run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" ForcedGraph.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/ForcedGraph/comparator.json) is at `palomar/ForcedGraph/comparator.json` from the archive root. Replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
