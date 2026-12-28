# Sharp finite Cheeger bounds with and without killing

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/FiniteCheeger/Challenge.lean) · [Credits](CREDITS.md)

For [Lawler and Sokal's finite graph question](../../../questions/lawler1988.4.json), the constant $1/2$ is sharp even on simple regular graphs with normalized rates, both for the spectral gap and for killing upon exit. At any rational $0<u<1/2$, a graph and a subset have exactly $h^*=h=u$ and their spectral minima approach $1-\sqrt{1-u^2}$.

The rate budget matters. Let $j_x$ be the total jump rate to other states and $K_x$ the killing rate. Under $j_x+K_x/2\le1$ as in (3.1) of [Lawler and Sokal](https://doi.org/10.1090/S0002-9947-1988-0930082-9), the infimum of $\lambda_0$ at prescribed $h$ is

$$
F(h)=
\begin{cases}
1-\sqrt{1-h^2} & 0\le h\le 4/5,\\
(4h-2)/3 & 4/5\le h\le2.
\end{cases}
$$

For $1\le h<2$ a two-state example attains the bound exactly. At $h=2$ a single state suffices. Under $j_x+K_x\le1$ the infimum is the curved expression throughout $[0,1]$. Without killing the gap has the same infimum at prescribed $h^*$. To use a budget $M>0$ evaluate the unit-budget bounds at $h/M$ or $h^*/M$ and multiply by $M$.

[Chen and Wang](https://doi.org/10.1214/aop/1019160118) give the curved bounds for full rates and infinite-state equality for the gap. [Odam, Proposition 5.4](https://doi.org/10.5281/zenodo.25131940) proves the reflecting segment limit for the gap. The manuscript prescribes the conductance at each finite length, treats the killing budget and realizes the small-conductance examples on regular graphs.

## Reproduction

Use Python 3.11 or later and the pinned [Lean project](lean). The [exact checks](checks/cheeger.py) enumerate cuts of small paths and their doubles, test Rayleigh inequalities with rational pivots and check the affine plane estimate and regular graph parameters.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/cheeger.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

For a fresh [archive](submission.zip) extraction run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" FiniteCheeger.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/FiniteCheeger/comparator.json) is at `palomar/FiniteCheeger/comparator.json` from the archive root. The replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
