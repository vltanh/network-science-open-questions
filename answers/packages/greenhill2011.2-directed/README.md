# Connectivity and mixing of head exchanges on regular digraphs

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/DirectedFlips/Challenge.lean) · [Credits](CREDITS.md)

[Greenhill, Section 1](https://doi.org/10.37236/721) asks about restricting head exchanges to preserve connectivity for regular directed graphs. The source permits degree one. Each connected labelled state at that degree is a directed Hamilton cycle, and every nontrivial two-arc head exchange disconnects it.

For $n\ge4$ the manuscript proposes the following bounds for simple labelled digraphs with indegrees and outdegrees $d$. Both use the uniform unordered arc-pair proposal of Greenhill's Figure 1.

| Acceptance test on a legal switch | Degree range | Proposed worst-case mixing time |
| --- | --- | --- |
| The output is connected | $2\le d\le n-1$ | $O(n^{101}(nd\log n+\log(1/\varepsilon)))$ |
| Adjacent tails, adjacent heads, or either test | $\lfloor n/2\rfloor\le d\le n-1$ | $O(n^{40}(nd\log n+\log(1/\varepsilon)))$ |

The first comparison joins components in order of their largest labels. Changes of joining can go through auxiliary arcs outside spanning trees. For the local test, a common successor suffices to simulate a switch by at most four moves. The smaller degrees above one remain open for this rule. The source does not specify a particular local acceptance test.

The [Lean library](lean/DirectedFlips) proves the numbered results, including the successor obstruction, pivot criterion, saturation and counting comparison. The graph constructions, their loads and the mixing bounds are manuscript proofs.

## Reproduction

Use Python 3.11 or later and the pinned Lean project. The [finite checks](checks/directed.py) use the Python standard library.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/directed.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

To replay from a fresh [archive](submission.zip) extraction, run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" DirectedFlips.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/DirectedFlips/comparator.json) is at `palomar/DirectedFlips/comparator.json` from the archive root. Replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
