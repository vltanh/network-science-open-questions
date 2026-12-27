# Positive fifth and sixth virial coefficients of three-dimensional hard spheres

[Research draft](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/VirialSigns/Challenge.lean) · [Comparator](lean/palomar/VirialSigns/comparator.json)

[Riddell and Uhlenbeck](../../../questions/riddell1953.3.json) distinguish the pressure coefficients in density, $B_n$, from those in activity, $b_n$. For hard spheres of diameter $a$ write $V=4\pi a^3/3$ for the excluded volume, so $B_2=V/2$. The draft gives deterministic bounds

$$
 0.1096 < \frac{B_5}{B_2^4} < 0.1126,
 \qquad \frac{B_6}{B_2^5}>0.01.
$$

These imply positivity through order six together with the lower-order formulas. **The all-order virial sign question remains open.** The positive numerical estimates collected by [Schultz and Kofke](https://doi.org/10.1103/PhysRevE.90.023301) extend farther. A [preprint by Na](https://doi.org/10.5281/zenodo.23364646) gives a geometric reduction and a high-precision evaluation of the fifth coefficient.

## The contact argument

Differentiate the labelled graph sum in the common diameter to fix an edge at contact. Classify the remaining graph by its connected components and sum the incident edges to the fixed pair. At order six, a term from adjacent marked vertices in a chordless cycle cancels a clique integral. A bound on a second clique integral uses part of the loss in the contribution of graphs with a cut vertex. Sections 7 through 9 enclose the surviving scalar integrals by integer interval calculations, angular expansions and Gaussian quadrature with explicit error bounds.

## Activity and perturbations

[Penrose](https://doi.org/10.1063/1.1703906) gives strict alternation from the chain bound for repulsions. Section 10 uses the nonsplittable trees of [Ramawadh and Tate](https://arxiv.org/abs/1501.00509v2), together with the virial bounds and estimates for extending a tree by a new level. At every order

$$
 (-1)^{n-1} n b_n \ge \frac7{16}\left(\frac{25V}{16}\right)^{n-1}\qquad(n\ge1).
$$

The activity radius is below $8/(25B_2)$. Partial sums of the renewal series furnish converging upper bounds. The construction gives a separate estimate for arbitrary integrable repulsive bonds. Section 11 gives a perturbation estimate for different bonds on different pairs. It preserves the virial signs through order six for hard pair distances within $1/800$ of one and for inverse-power repulsions with exponent at least $1100$.

Section 12 treats the fourth virial coefficient for the bond $1-\exp(-r^{-k})$ independently. [Wheatley](https://doi.org/10.1021/jp040709i) reports opposite numerical signs at $k=5.25$ and $k=5.5$. The draft proves **a unique sign transition on $k>3$**, from negative to positive, at $5.45995<k_0<5.45996$.

## Verification

The [Lean statements](lean/palomar/VirialSigns/Challenge.lean) include unconditional integral inequalities, signed finite sums, recurrence results and implications with explicit hypotheses. The [statement correspondence](docs/REPORT.md) identifies the geometric and numerical inputs to those implications. The numerical certificates run separately from Lean.

Use Python 3.11 or later with `python-flint==0.9.0`, a C++17 compiler with signed 128-bit integers and the [pinned Lean toolchain](lean/lean-toolchain). Run the hard-sphere and stability checks from this directory.

```sh
sha256sum -c MANIFEST.sha256
python3 checks/identities.py
scratch="$HOME/.local/state/agent-scratch/virial-signs"
mkdir -p "$scratch"
g++ -std=c++17 -O3 -ftrapv checks/geometry.cpp -o "$scratch/geometry"
"$scratch/geometry"
python3 checks/angular.py
```

The inverse-power transition uses separate certificates.

```sh
python3 checks/soft_sweep.py
python3 checks/soft_value.py
```

The [archive](submission.zip) contains the Lean project at its root. The challenge uses statement placeholders. The [solution](lean/palomar/VirialSigns/Solution.lean) imports the proofs independently. The [replay](checks/replay.py) expects a trusted local build, audits axiom dependencies and compares fresh exports with Lean, Nanoda and verified Con-Ron.

```sh
(cd lean && lake build)
python3 checks/replay.py
```

[Credits](CREDITS.md) identify the research and verification roles.
