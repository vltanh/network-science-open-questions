# How many bits for RANCUBIC?

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/CubicPrecision/Challenge.lean) · [Credits](CREDITS.md)

For [Wormald's recursive cubic graph sampler](../../../questions/wormald1984.3.json), take

$$
K=10+\left\lceil\log_2(1/\min(1,\varepsilon))\right\rceil,\qquad
F=K+4\lceil\log_2 n\rceil .
$$

For even $n\ge4$ and $\varepsilon>0$, this precision suffices for relative error at most $\varepsilon$ on **each labelled graph**. For example, $n=1000$ and $\varepsilon=1/100$ require at most $57$ significant bits under this bound. The estimate includes graph histories in which rare branches occur repeatedly.

Use an exponent of sufficient range. Truncate positive operations downwards and keep zero exact. Store each cumulative count, using the last one as the total $Y$. Draw a fresh uniform word $t$ in $0,\ldots,2^F-1$. Select the half-open interval containing the truncated product $Yt/2^F$. For integer choices use the floor plus one.

Use the class sizes of [Wormald (1984), Lemmas 2.1 to 2.9](https://doi.org/10.1016/0196-6774(84)90030-0). The printed equation (2.3) omits the label factor $j$ in the first term. The cumulative count at order four is $12$. The [table discussion](docs/paper.pdf#page=2) gives the precise branch conventions and the effect of the printed discrepancies.

## Reproduction

Use Python 3.11 or later and the pinned [Lean project](lean). The checks compare finite word counts with the exact ceiling formula, test count tables and derive the entire output law at orders four and six by summing histories over the rationals.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/precision.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

For a fresh [archive](submission.zip) extraction run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" CubicPrecision.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/CubicPrecision/comparator.json) is at `palomar/CubicPrecision/comparator.json` from the archive root. The replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
