# The peak in the mean number of complex components of a critical random graph

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Excess/comparator.json) · [Credits](CREDITS.md)

[Łuczak, Pittel and Wierman](../../../questions/luczak1994.1.json) conjectured that the limiting mean increases to one. The draft shows a unique peak above one. In the critical window the mean first reaches one near $2.525117$ and attains its maximum near $2.966177$. The proposed refutation uses only the conditional mean at small excesses and published asymptotics. The peak argument uses likelihood ratios of the successive excess times.

Lean proves the mixture statements under explicit hypotheses. The application to the graph models, including the Airy analysis, is in the paper. Expert review remains open.

## Reproduction

Use Python 3.11 or later in a virtual environment and the pinned Lean toolchain. The interval check uses Python assertions.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -m pip install python-flint==0.9.0
python3 -B checks/peak.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the axioms and check the comparator using Lean, Nanoda and verified Con-Ron.
