# Relaxation and mixing by two-arc switches on regular digraphs

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/HeadSwitch/Challenge.lean) · [Credits](CREDITS.md)

For [Greenhill's switch chain](https://doi.org/10.37236/721), let $s=\min(d,n-1-d)>0$ and $\tau=nd^2/s$. The proposed relaxation time is $\Theta(\tau)$, uniformly in $d$. For $0<\varepsilon\le1/4$ and all sufficiently large $n$, the proposed worst-case total variation bounds are

$$c\tau(\log n+\log(1/\varepsilon))\le t_{\rm mix}(\varepsilon)\le C\tau(s^2\log n+\log(1/\varepsilon)).$$

At fixed accuracy the order is $n\log n$ for fixed degree, and $n^3\log n$ for fixed positive complementary degree. For growing $s$, the bounds leave a factor of $s^2$.

The proposal exchanges heads of two uniformly chosen distinct arcs when legal. Opposite arcs may coexist. The proofs account for the forbidden diagonal in pair resampling, compare a lift of the walk to unrestricted random transpositions and distinguish a cyclic start by its singular value.

The [Lean library](lean/HeadSwitch) proves the numbered projection, likelihood, matrix and fluctuation estimates. The graph constructions and bounds on the spectral gap and mixing times are manuscript arguments.

## Reproduction

Use Python 3.11 or later and the pinned Lean project. The [exact checks](checks/rates.py) use the Python standard library.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/rates.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

To replay from a fresh [archive](submission.zip) extraction, run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" HeadSwitch.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/HeadSwitch/comparator.json) is at `palomar/HeadSwitch/comparator.json` from the archive root. Replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
