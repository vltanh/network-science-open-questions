# Sampling unlabelled tournaments by scores and automorphisms

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sampler and tests](checks/tournaments.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/ScoreOrbits/comparator.json) · [Credits](CREDITS.md)

[Kannan, Tetali and Vempala](../../../questions/kannan1999.3.json) suggest choosing scores before running a lazy triangle reversal chain on labelled tournaments. The draft distinguishes convergence in total variation from achieving a tolerance specified at a given order. A sample is a tournament representing an isomorphism class. The class is the object required to have uniform probability.

| Procedure | Error in total variation from uniform classes |
| --- | --- |
| Binomial scores conditioned on the sum and feasibility, then a uniform labelled realization | Asymptotic to $1/(2\sqrt{\pi n})$ |
| Best possible score prior, then a uniform labelled realization | Asymptotic to $2\binom n3 2^{4-2n}$ |
| Marked permutation sampler | Zero |

The first error is unavoidable to leading order under any continuation preserving the drawn scores. The second bound applies to uniform conditional sampling and loses at most the mean conditional mixing error when a chain is used. A correction on an exceptional branch suffices for arbitrary accuracy.

## Reproduction

Use Python 3.11 or later and the pinned Lean toolchain. Run in this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/tournaments.py
python3 -B -c 'from checks.tournaments import sample; print(sample(12))'
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The sampler returns outgoing neighbors indexed from zero. It uses independent fair bits from Python's system random source by default. The small-order tests enumerate isomorphism classes by adjacent label swaps, check exact probabilities for both proposals and solve the prior optimization by piecewise linear overlap. They also check conditional score jumps for the balanced array and fair tournament models. The Python sampler uses arbitrary-precision masks. The expected quadratic time bound concerns the manuscript's word algorithm.

The Lean library proves the numbered finite results, including the triangle switching count and the general marked orbit probability identity. The likelihood and limit calculations, estimates over permutation supports and the implementation are outside Lean. The draft awaits expert review.

To check the [archive](submission.zip), extract it into an empty directory, run `lake build` there and run `python3 -B checks/replay.py /path/to/extracted/project` here. Replay uses Lean, Nanoda and verified Con-Ron.
