# Power sums for exact table counts with fixed margins

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/HallTables/comparator.json) · [Credits](CREDITS.md)

[Diaconis and Gangolli](../../../questions/diaconis1995.3.json) ask for a practical evaluation of the Hall scalar product of complete symmetric functions expanded in power sums. With few columns, a signed sum of prefix and suffix sweeps evaluates the product after contracting the power sum factors against the column margins. With small margins, polynomial differentiation generates the matching power sum coefficients directly. The manuscript gives the derivation, arithmetic costs and measurements. Expert review is open.

The signed calculation reproduces the published counts for the artificial table and the hair and eye color table, including the latter's 1,225,914,276,768,514 tables of total 592. The coefficient calculation reaches unequal margin profiles of total 3600 with entries at most three. The methods require suitable dimensions or margin bounds.

## Exact counting

Use Python 3.11 or later, a C++17 compiler, and GMP with C++ bindings. Run from the package directory with assertions enabled. Use an unused build path.

~~~sh
build=$(mktemp -d -p "$HOME/.local/state/agent-scratch")
g++ -std=c++17 -O3 -Wall -Wextra -pedantic checks/sweep.cpp -lgmpxx -lgmp -o "$build/sweep"
python3 -B checks/verify.py "$build/sweep"
python3 -B checks/bench.py "$build/sweep"
~~~

Each program reads one line per instance with nonnegative integer fields giving row count, column count, row sums and column sums. The example has row and column sums $(2,1)$ and prints `2`.

~~~sh
echo '2 2 2 1 2 1' | "$build/sweep"
echo '2 2 2 1 2 1' | python3 -B checks/powers.py
echo '2 2 2 1 2 1' | python3 -B checks/bounded.py
~~~

- [sweep.cpp](checks/sweep.cpp) chooses an orientation by estimated work. Pass `--as-given` to keep the input orientation. Individual fields must fit a signed 64-bit integer. Each total must be strictly below the maximum index and the projected boxes must fit both the index range and available memory.
- [powers.py](checks/powers.py) streams coefficients when both margin lists have maximum at most three.
- [bounded.py](checks/bounded.py) treats any fixed bound and delegates to `powers.py` when applicable. Its costs grow quickly with the margin bound.

[Verification](checks/verify.py) compares exact answers with direct enumeration and rational power sum expansions, and tests recurrences, zeros, unequal totals and repeat margins. [Benchmarking](checks/bench.py) runs fresh processes and reports elapsed seconds and Linux peak child memory in KiB. The digests are for decimal ASCII without a newline.

## Lean checks

~~~sh
sha256sum -c MANIFEST.sha256
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` for the axiom audit and fresh comparisons with Lean, Nanoda and verified Con-Ron. The checks cover the finite and polynomial identities in [the correspondence](docs/alignment.md).
