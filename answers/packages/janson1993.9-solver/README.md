# Automatic solution of two multigraph recurrences

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/ExcessSolver/Challenge.lean) · [Comparator](lean/palomar/ExcessSolver/comparator.json)

The [question](../../../questions/janson1993.9.json) asks whether a computer can recover the closed forms of the ordinary and primed coefficients in [The birth of the giant component](https://arxiv.org/abs/math/9310236). The [input](checks/inputs.py) gives the raw coupled recurrences. The [solver](checks/solver.py) searches factorial quotients, interpolates across the missing parity, guesses a differential equation and checks a polynomial certificate.

For $D=z\,d/dz$ both inputs yield

$$
 \frac{3^d(6r-2d)!}{288^r(3r-d)!(2r-d)!}\,[z^d]F^{2r-d}B
$$

with $F(0)=1$. The ordinary solution has $B=1$ and $[z^n]F=4^n3!/(n+3)!$. In the primed solution $B=F+DF/3$ and $(3-12z^2-4zF)B^2+12zB-3=0$. The manuscript gives finite sums for these coefficients. The search uses a bounded family of possible forms.

## Reproduction

Use Python 3.11 or later and the [pinned SymPy release](checks/requirements.txt). Run these commands from this package in a virtual environment.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -m pip install -r checks/requirements.txt
python3 -B checks/discover.py
python3 -B checks/verify.py
~~~

The [discovery script](checks/discover.py) prints the recovered scale, equations, multipliers, Newton rows and division results. Its `--degree` option sets the last diagonal to print. Use `--export /path/to/new.json` to save the sparse polynomial quotients to a new file. The [tests](checks/verify.py) compare with the original coupled rules, check the ordered tree sums, change the input weights and test rejection of false certificates.

Lean checks the general theorem, including the construction, regularity of the recovered equations, differential reduction and Newton coefficients. SymPy performs the concrete polynomial divisions. See [formal scope](docs/alignment.md) for the separation between the computations and the formal assertions.

Use the [Lean toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json).

~~~sh
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron. Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
