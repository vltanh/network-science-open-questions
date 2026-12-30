# Exploration tails for the algorithms of Angluin and Valiant

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Credits](CREDITS.md)

[Angluin and Valiant, Section 13(iii)](https://doi.org/10.1016/0022-0000(79)90045-X) ask how the constants in the guarantees of their original randomized algorithms interact. A call of SELECT explores and deletes one edge or reports exhaustion.

The draft gives sharp exploration budgets for uniform fixed-size inputs with at least $c n\log n$ edges. Set $b=1$ for either Hamiltonian algorithm, including distinct prescribed endpoints, and $b=1/2$ for perfect matching on even orders. For any $\alpha>0$, the smallest $M$ admitting a fixed $c$ and failure probability $O(n^{-\alpha})$ before $M n\log n$ calls is $M=b+\alpha$. One may take $c=25(1+b+\alpha)$. The least admissible $c$ remains open.

For $M>b$ and $c\ge25(1+M)$, the worst failure probability is asymptotic to $L n^{b-M}$ with $L=1$ for Hamiltonian search and $L=\sqrt{2/\pi}$ for matching. Complete inputs attain the asymptotic bounds. The paper gives limiting probabilities at $M=b$ and for shifts of order $n$ calls.

The proof tracks untouched vertices. With $2j$ vertices free in the matching algorithm, every free vertex except the pivot is untouched, giving $2j-1$ possible targets. For Hamiltonian search, coverage still leaves a closing edge to find. Its prior deletion history can be studied by temporarily omitting the terminal from the row orders.

## Reproducible checks

Use Python 3.11 or later, a C++17 compiler, the [Lean toolchain](lean/lean-toolchain) and the pinned Mathlib. From this package run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/finite.py
mkdir -p "$HOME/.local/state/agent-scratch"
scratch=$(mktemp -d -p "$HOME/.local/state/agent-scratch")
g++ -std=c++17 -Wall -Wextra -pedantic -O3 checks/trials.cpp -o "$scratch/trials"
"$scratch/trials" | cmp - checks/trials.csv
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Trials](checks/trials.cpp) uses a fixed SplitMix64 stream with rejection for bounded integer choices. In the [data](checks/trials.csv), $c=-1$ denotes the complete input. Success, exhaustion and unfinished counts use strict deadlines, with the same trajectories across deadlines within each parameter setting. The C++ program checks each certificate against deleted edges. [Exact checks](checks/finite.py) exercise the time-dependent comparison bounds, the weighted star inequality and the product inequality, then check the data for consistent deadlines and counts.

For an isolated proof replay, unpack [the Lean archive](submission.zip) in an empty directory, build there with `lake build`, and run `python3 -B checks/replay.py /path/to/extracted/project` from this package. The script checks shared definitions, proof dependencies and fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Only the Challenge statements use `sorry`.

Lean proves the numbered finite estimates. The graph model, its comparison to these estimates, the limiting laws and the experiment are manuscript arguments. The [scope table](docs/alignment.md) identifies the boundary. Expert review is open. The [Lean sources](lean) use the [Apache 2.0 license](lean/LICENSE).
