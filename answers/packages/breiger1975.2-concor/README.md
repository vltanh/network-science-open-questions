# Paired columns and sharp bounds for balanced CONCOR

[Research draft](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Formal claims](lean/palomar/PairedConcor/Challenge.lean) · [Proof coverage](docs/REPORT.md) · [Credits](CREDITS.md)

This is a **partial answer** to [breiger1975.2](../../../questions/breiger1975.2.json). Let $R$ be the first Pearson correlation matrix of real data with nonconstant columns.

* If a permutation sends each column of $R$ to its negative, the Pearson orbit converges geometrically. Its limit is $ss^\top$ for a prescribed sign vector $s$ exactly when some iterate has $s_i s_j R_{ij}>0$ everywhere. Partners then have opposite signs. The Gram matrices of antipodal coordinate vectors illustrate stationary exceptions.
* For **any** correlation matrix $R$ and balanced signs $s$, the inequalities $s_i s_j R_{ij}\ge (2\sqrt5-3)/11$ guarantee geometric convergence to $ss^\top$. The bound includes equality. A sharp one-step estimate gives strict improvement after two steps at the cutoff. The exact attraction basin remains open.
* The uncentered map that takes the cosines between columns converges geometrically on every correlation matrix. This conclusion transfers to Pearson iteration when all iterates are centered. Pairing is a sufficient condition on the initial matrix.

The [original question](https://doi.org/10.1016/0022-2496%2875%2990028-0) asks for general convergence and exceptional matrices. The draft leaves arbitrary higher orders outside the stated hypotheses unresolved. The [literature discussion](docs/paper.pdf#page=7) distinguishes the low-order classifications and local convergence results.

## Reproduction

Use Python 3.10 or later, Lean via Elan and the dependencies pinned in [lake-manifest.json](lean/lake-manifest.json). From this package run

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/correlations.py
cd lean
lake build
lake env lean scripts/Audit.lean
cd ..
python3 -B checks/replay.py
```

For a clean replay from the package directory, choose a fresh directory on disk.

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" PairedConcor.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [archive](submission.zip) contains the Lean project. Comparator uses [palomar/PairedConcor/comparator.json](lean/palomar/PairedConcor/comparator.json) relative to its root. The replay exports fresh terms for Lean, Nanoda and verified Con-Ron. Only the comparison statements in the Challenge contain proof placeholders. The [Solution](lean/palomar/PairedConcor/Solution.lean) imports the proved library. The executable examples check exact projected inequalities and numerical trajectories separately.
