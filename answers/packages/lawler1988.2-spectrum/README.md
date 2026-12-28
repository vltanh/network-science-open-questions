# Conductance and spectral inclusion for nonreversible chains

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/FiniteSpectrum/Challenge.lean) · [Credits](CREDITS.md)

[Lawler and Sokal](../../../questions/lawler1988.2.json) ask for a spectral inclusion in terms of conductance alone. [Mehta and Schulman](https://doi.org/10.1137/1.9781611975994.73) supply the obstruction. Their doubly stochastic matrices have $k_n\to0$ and nontrivial spectrum $\{0\}$. For fixed $k>0$, the generators $(k/k_n)(I-P_n)$ have conductance $k$ and mean-zero spectrum $\{k/k_n\}$. Each has bounded rates. With no common rate cap, no bounded set can meet every such spectrum.

## Proposed finite bounds

On $d+1$ states of positive stationary mass with $k>0$, some mean-zero spectral point $z$ satisfies

$$
|z|^2\le dk\operatorname{Re}z.
$$

The inequality is strict for $d>1$. Another point, possibly the same, has real part at least $k$. Exactly the singleton spectra $\{a\}$ with $k\le a<dk$ occur for $d>1$. For $d=1$ the only one is $\{k\}$. The proof compares the Green trace with the reciprocal cut ratio. A chain that resets or advances its age realizes every interior value.

Over all finite sizes, every set meeting all spectra must contain the real ray $[k,\infty)$ even for the uniform stationary law. The ray itself misses the mean-zero spectrum of the directed triangle. The [uniform clock](lean/FiniteSpectrum/Minimum.lean) gives exact conductance $n/[m(\ell+1)]$ and expansion $\ell/[m(\ell+1)]$ for $m=\lfloor n/2\rfloor$ and $\ell=n-m$. The order of the expansion already follows from the prefix cut in [Jerison, Example 2.4](https://arxiv.org/abs/1310.8021) together with the published lower bound.

## Reproduction

Use Python 3.11 or later and the pinned [Lean project](lean). The [exact checks](checks/spectrum.py) enumerate cuts and compute powers, characteristic polynomials and inverse traces using rational arithmetic.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/spectrum.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

For a fresh [archive](submission.zip) extraction run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" FiniteSpectrum.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/FiniteSpectrum/comparator.json) is at `palomar/FiniteSpectrum/comparator.json` from the archive root. The replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
