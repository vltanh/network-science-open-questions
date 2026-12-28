# The area cost of bounded delay in grid layouts

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/DelayLayout/Challenge.lean) · [Credits](CREDITS.md)

[Bhatt and Leighton](../../../questions/bhatt1984.1.json) ask whether bounding capacitive delay can force asymptotically greater area, even with unrestricted rerouting. The proposed example overlays a binary tree on a subdivided $n$ by $n$ grid for $n=2^p$. Its maximum degree is four and its ordinary area is $\Theta(n^2)$. Every fixed delay bound $c$ forces area

$$
\Omega_c\left(n^2\left(\frac{\log n}{(\log\log n)^2}\right)^{1/8}\right).
$$

The [original model](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-305.pdf) uses unit-thickness processors that wires cannot cross. A short graph path from a typical grid vertex to the tree root must cover a macroscopic distance in logarithmically many steps. Bounded delay forces a long processor near that start on many scales. Short row and column paths would then have to cross a processor wherever the grid images are close to affine.

More generally, suppose the original vertices of a subdivided grid are at graph distance at most $H$ from a common root. In area $Bn^2$ and with delay at most $c$ the proposed bound is

$$
B^4(1+c)(1+H/\log n)=\Omega(\sqrt{\log n}/\log\log n).
$$

The formal result bounds the number of scales under explicit path and local score hypotheses. The manuscript uses the layout geometry to verify those hypotheses. The asymptotic area separation is a research claim.
## Reproduction

Use Python 3.11 or later and the pinned [Lean project](lean). The [exact checks](checks/layout.py) test the drawing, first passage times, translated contrasts and geometric constants.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/layout.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

For a fresh [archive](submission.zip) extraction run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" DelayLayout.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/DelayLayout/comparator.json) is at `palomar/DelayLayout/comparator.json` from the archive root. The replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
