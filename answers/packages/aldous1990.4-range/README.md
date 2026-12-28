# An exponential upper tail for the range of a reversible Markov chain

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Comparator](lean/palomar/RangeTail/comparator.json)

Aldous's [Conjecture 14](../../../questions/aldous1990.4.json) asks how quickly a symmetric Markov chain can visit new states. Let $C_m$ count distinct states among $m$ observations, including the initial visit. The manuscript proposes that for each fixed $\epsilon>0$ and all sufficiently large $n$,

$$\Pr\left(\exists m\ge1:\ C_m>(1+\epsilon)n(1-e^{-m/n})\right)\le e^{-cn}$$

with $c>0$ uniform over stationary reversible chains on $n$ states. For symmetric matrices and for simple walks on simple graphs the estimate holds for every initial law. A biased walk started at a rare endpoint shows why the starting law matters in general.

The proof uses forward and reversed transition counts under conditioning, a delay chosen from diagonal return probabilities, and a comparison of discoveries with products of predicted miss probabilities. A large discrepancy admits a test involving few factors. Counting those tests makes it possible to apply a concentration inequality despite the dependence of the weights on the path.

## Verification

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For an independent build, extract [the Lean archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` here. The replay checks allowed axioms and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [exact checks](checks/verify.py) test all binary eligibility patterns of length eleven at several delays, all symmetric stochastic matrices on three states with entries in thirds, a periodic chain and a reflected biased walk. They verify path reversal, predictability, conditional discovery inequalities, delay charges, the stopped product and penalized thinning. The [scope report](docs/alignment.md) distinguishes the finite Lean results from the stochastic argument. See [credits](CREDITS.md) for sources and review.
