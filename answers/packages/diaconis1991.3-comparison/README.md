# When does each canonical path bound give the better spectral gap estimate?

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/PathComparison/Challenge.lean) · [Credits](CREDITS.md)

[Diaconis and Stroock](../../../questions/diaconis1991.3.json) ask which path estimate gives the smaller upper bound on the second eigenvalue. For one prescribed path per ordered pair, write $C_{if}$ for the total demand mass using directed arc $i$ and undirected edge $f$. Divide each column by the greater of the length-weighted loads in its two directions, denoted by $D_f$.

The resulting matrix $A$ gives a direct test. Set $z_f=D_f/(Q(f)K)$, where $Q$ is the reversible conductance and $K=\max_f D_f/Q(f)$. Then $\kappa/K=\max_i (Az)_i$. The $K$ estimate is stronger if this value exceeds one, and the $\kappa$ estimate is stronger if it is less than one.

For fixed stationary law and routes omitting holding steps, allow the conductances and holding probabilities to vary. The maximum ratio is the largest row sum of $A$. The infimum is its smallest column maximum. If reversed demands use reversed paths, $\kappa\le K$ throughout exactly when $D_f$ is constant along each path.

Consistent paired simple paths have $\kappa/K\le n/2$ on $n$ states, with sharp constant. Arbitrary tie choices can make the ratio quadratic even for shortest paths. The [formal project](lean) proves the numbered array results. The graphical applications and asymptotic examples are manuscript arguments.

## Reproduction

Use Python 3.11 or later and the pinned Lean project. The [tests](checks/ratios.py) use rational arithmetic and the Python standard library.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/ratios.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

To replay from a fresh [archive](submission.zip) extraction, run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" PathComparison.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/PathComparison/comparator.json) is at `palomar/PathComparison/comparator.json` from the archive root. Replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
