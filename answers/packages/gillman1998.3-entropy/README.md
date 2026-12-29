# Estimating the entropy rate of a binary hidden Markov source

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/LabelEntropy/comparator.json) · [Credits](CREDITS.md)

[Gillman's problem](../../../questions/gillman1998.3.json) allows multiple hidden successors with the same observed label. Let $L=\lceil\log_2(S+1)\rceil$ for a stationary irreducible chain on $S$ states. Let $R$ be the larger of one and the operator norm of $(I-P)^{-1}$ on centered functions in $L^2(\pi)$. At lengths $N=L2^j$ the draft gives

$$\operatorname{Var}[-\log p_N(Y_1,\ldots,Y_N)]\le 52^2N(L+R).$$

With a supplied model, the estimator uses $O((L+R)\varepsilon^{-2}\log(1/\delta))$ consecutive labels to estimate the entropy rate in bits within $\varepsilon$ except with probability $\delta$. Simulation with a supplied rational model gives an approximation independent of $R$.

With only the labels, a universal block code runs in polynomial time in the data length. Its sufficient length can be exponential in $1/\varepsilon$. A hidden-state code gives polynomial sample size and runs in polynomial time for fixed $S$. The draft leaves joint polynomial complexity in $S$, $R$ and $1/\varepsilon$ for unknown sources open. Uniform accuracy without dependence on the chain is impossible.

## Estimators

[Python implementations](checks/entropy.py) use rational probabilities. A model is a tuple of stationary masses, transition rows and binary labels in matching state order. Use Python integers and `fractions.Fraction` for the parameters. The source must be stationary. The simulation routine accepts a supplied stationary mixture even when the transition matrix is reducible.

* `sample_plan(S, R, epsilon, delta, mode)` gives a conservative batch length and count for mode `"model"`, `"hidden"` or `"block"`. The large sufficient bounds are designed for proof.
* `estimate(labels, n, b)` runs the block code on batches of length `n` with randomized skips. Supply at least `3*n*b` labels. For the model-based version pass `assign=lambda word: likelihood(word, model)`. For the hidden-state code pass `assign=lambda word: hidden_code(word, S)`.
* `simulate(model, epsilon, delta)` uses independent simulations and integer code lengths.

The [formal scope](docs/alignment.md) separates the finite inequalities and dyadic comparison from the probabilistic application.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/entropy.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract [the archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The tests enumerate word laws and check zero probabilities, periodicity, multiple hidden successors, nonreversibility, rational universal assignments and clipped circular identities. Numerical log evaluations use floating point.
