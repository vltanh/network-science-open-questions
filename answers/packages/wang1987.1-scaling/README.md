# Removing half powers can slow iterative scaling for directed blockmodels

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/QuasiScale/comparator.json) · [Credits](CREDITS.md)

[Wang and Wong](../../../questions/wang1987.1.json) conjectured that dropping the half powers can cost convergence but speeds up every convergent fit. In the draft, the ordinary algorithm converges strictly faster on a cone of common starting values. A separate example with positive updates converges to a table with different reciprocity odds across blocks.

The rule deletes the half powers displayed in the Appendix. The examples distinguish printed complements from current masses. The positive failure uses the single multiplier printed for a mutual pair in the baseline class. Speed is measured per full cycle.

## Verification

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/scaling.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean replay, extract [the archive](submission.zip) into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` here to audit axioms and replay the comparison with Lean, Nanoda and verified Con-Ron. Lean proves the asymptotic comparison for the printed homogeneous cycles. The correspondence table identifies the manuscript arguments.
