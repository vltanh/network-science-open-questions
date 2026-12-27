# Counting and intersecting the maximal cliques of a k-plex

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/PlexCliques/Challenge.lean) · [Credits](CREDITS.md)

**A nonempty 3-plex has a complete clique graph exactly when it has a universal vertex.** For a 4-plex this fails. Take the complement of a triangle with one private leaf at each vertex. Every pair of maximal cliques intersects, yet some triple has empty intersection.

The [question of Seidman and Foster](../../../questions/seidman1978.1.json) concerns the number, sizes and intersections of the maximal cliques of a given $k$-plex. Its complement $H$ has maximum degree at most $k-1$. The [examples from their Figure 1](docs/paper.pdf#page=1) illustrate how graphs with the same degree sequence can give different answers.

* To count ordered $r$-tuples, cut $H$ at any boundary of size $b$ on the processed side. Each boundary vertex is selected, covered or waiting in each row. The resulting partition into at most $3^{rb}$ rectangles gives an exact weighted count. Even with overlaps that many rectangles may be necessary across a specified cut, already for a 3-plex.
* To test a proposed common intersection $U$, require a clique and form $H$ on the common neighbors outside $U$ in the original graph. For $r\ge1$ this residual graph must have a total dominating set inducing an $r$-colorable graph. The condition suffices. Rows may repeat.
* For $k\ge3$, $k-1$ rows suffice for every realizable intersection. At this bound it is enough to check that $U$ is a clique and the residual graph has no isolates. Complements of clique coronas show sharpness. The representatives may be chosen from the full family of maximal cliques.

[The sweep](checks/cliques.py) takes adjacency bit masks of $H$. Calling `sweep(h, 2, labelled=True)` gives ordered pairs of maximal cliques as vertex masks. The default `sweep(h, 2)` counts pairs by the sizes of the first difference, second difference and intersection. The state bound applies to a cut. The labelled output can be exponentially large.

## Reproduction

Use Python 3.11 or later and the Lean toolchain and dependencies pinned in [lean](lean). From the package directory run

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/cliques.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

For a fresh extraction run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" PlexCliques.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [archive](submission.zip) contains the Lean project. The [comparator](lean/palomar/PlexCliques/comparator.json) is at `palomar/PlexCliques/comparator.json` from its root. The replay compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
