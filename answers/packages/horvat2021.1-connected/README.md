# Connected switches and the communicating classes of local flips

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/ConnectedMoves/Challenge.lean) · [Credits](CREDITS.md)

[Horvát and Modes, Section 2.1](https://doi.org/10.1088/2632-072X/abced5) ask about the mixing time of connected switching and local flips. The draft treats simple labelled realizations of a prescribed degree sequence. A global proposal chooses a pair of distinct edges uniformly and a uniform alternative pairing. It holds on a nonsimple or disconnected output. A flip requires a retained central edge on a path through the proposed pair.

For $m$ edges and $n$ vertices, let $r=m-n+1$ and let $t$ be the maximum number of tree components among all unrestricted realizations. The proposed global mixing bound is

$$n^{O(1+\min\{r,t\})}\log(1/\epsilon).$$

The cycle rank bound uses a word representation and a repair on at most $26r$ vertices. The tree component bound uses the unrestricted switch gap in the preprints of [Short](https://doi.org/10.5281/zenodo.23295359) and [Zhao](https://doi.org/10.5281/zenodo.25166797). Each tree component needs at least two leaves.

The draft characterizes flip classes by split factors and connected components. Under irreducibility, global switches admit short flip routes and the mixing bound transfers. For example, a universal vertex above a perfect matching leaves each state isolated under flips.

The general global mixing question remains open when both parameters grow. The manuscript distinguishes the multigraph edge-copy proposal from uniform sampling of vertex-labelled multigraphs.

The [Lean library](lean/ConnectedMoves) proves the numbered results on forced entries, split extraction, word operations, the balance and support bounds, and the counting comparison. The graph constructions, class characterization and mixing conclusions are manuscript proofs.

## Reproduction

Use Python 3.11 or later and the pinned Lean project. The [finite checks](checks/connected.py) use the Python standard library.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/connected.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

To replay from a fresh [archive](submission.zip) extraction, run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" ConnectedMoves.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/ConnectedMoves/comparator.json) is at `palomar/ConnectedMoves/comparator.json` from the archive root. Replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
