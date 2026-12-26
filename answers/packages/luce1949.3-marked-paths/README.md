# Counting redundant walks by marking interior vertices

[Research draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/MarkedPaths/Challenge.lean) · [Comparator](lean/palomar/MarkedPaths/comparator.json)

[Luce and Perry](../../../questions/luce1949.3.json) ask for the matrix $R_N$ of walks with a repeated vertex, using $X$ and the earlier $R_k$ on that same matrix. The [published cluster identity](../../literature--luce1949.3--cycle-clusters.json) gives a recurrence by forbidding the words of simple directed cycles. The constant term of the simple-path series is the identity matrix. Its positive-length diagonal entries vanish.

## A recurrence with required vertices

Let $M_t(S)$ sum the weights of simple paths of length $t$ containing all vertices in $S$. The empty set reads $X^t-R_t$. Removing the first arc from a simple path starting at $i$ leaves a simple tail avoiding $i$, so

$$
M_{t+1}(S)_{ij} = [X(M_t(S\setminus\{i\})-M_t(S\cup\{i\}))]_{ij}.
$$

Thus $R_N(i,j)=[XR_{N-1}+XM_{N-1}(\{i\})]_{ij}$. For distinct endpoints and $N\ge2$, the double repetition term of Luce and Perry is $[XM_{N-2}(\{i,j\})X]_{ij}$. The products retain their order over any ring with identity.

A lookup removes the endpoints from its required set. At positive length $t$ the set needs at most $\min(t-1,N-t)$ vertices. For integer counts on a complete loopless digraph on $q\ge N+1$ vertices, setting the largest sets to zero at length $t=N-r$ for $1\le r<t$ changes every off-diagonal prediction. [Theorem 8](docs/paper.pdf#page=6) gives the signed error. The test concerns the stated table recurrence.

## Reproduce the checks

From this directory use Python 3.11 or later and the toolchain selected by [lean-toolchain](lean/lean-toolchain).

```sh
sha256sum -c MANIFEST.sha256
python3 checks/paths.py
(cd lean && lake build)
python3 checks/replay.py
```

The [walk check](checks/paths.py) enumerates equal pairs of positions and signed clusters directly. It tests the recurrence on binary digraphs, signed weights and polynomials in noncommuting letters. Complete digraphs test the signed loss.

The [archive](submission.zip) contains the contents of `lean/` at its root. Use an empty directory when extracting it. Lake uses the dependencies pinned in [the manifest](lean/lake-manifest.json). [Challenge](lean/palomar/MarkedPaths/Challenge.lean) contains statement placeholders. [Solution](lean/palomar/MarkedPaths/Solution.lean) imports the proofs independently of Challenge.

[Replay](checks/replay.py) assumes a trusted local build. It runs the axiom audit and compares fresh exports using Lean, Nanoda and verified Con-Ron. The audit covers private helpers and permits only `propext`, `Classical.choice` and `Quot.sound`. See [credits](CREDITS.md) for research and verification roles.
