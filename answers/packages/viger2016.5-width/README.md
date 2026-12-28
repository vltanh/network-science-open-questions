# Logarithmic isolation width for prescribed degrees with bounded second moment

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Isolation/comparator.json) · [Credits](CREDITS.md)

The [question of Viger and Latapy](../../../questions/viger2016.5.json) concerns simple labelled realizations conditioned to have no component smaller than a threshold. If the mean degree exceeds two by a fixed margin and the mean squared degree is bounded, the draft proves a logarithmic width bound. The proof allows a positive fraction of leaves. A family of mean degree 3.97 requires logarithmic width. The dependence on the second moment leaves the general question open.

The Lean proofs cover the numbered finite lemmas. The main bounds and graph arguments are manuscript proofs.

## Verification

Use Python 3.11 or later and the pinned Lean toolchain in this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/width.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay, extract [the archive](submission.zip) in an empty directory and run `lake build` there. From this directory run `python3 -B checks/replay.py /path/to/extracted/project` to audit the proofs and check the comparison with Lean, Nanoda and verified Con-Ron.
