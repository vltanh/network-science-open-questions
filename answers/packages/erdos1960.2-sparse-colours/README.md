# The square-root window for colouring sparse random graphs

[Hexagon Math](https://hexagonmath.org/abs/2612.11986v1) · [Main paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/SparseColours/Challenge.lean) · [Comparator](lean/palomar/SparseColours/comparator.json)

[Liu, Section 8](https://hexagonmath.org/pdf/2612.02289v1#page=20) asks how many random edges take a graph from probably colourable to probably uncolourable. A related question asks how soon the graph fails again if we remove the failing edge and resume independent sampling.

## The answer

Fix $q\ge3$ colours and allow a budget $0\le r\le Rn$ of monochromatic edges, for fixed $R$. The cost is the minimum number of such edges over all assignments of colours. At $r=0$ feasibility means proper colouring.

* **Width.** Add the edges of the complete graph in uniform random order. The first time $H$ that cost exceeds $r$ has variance $\Theta(n)$. Any two distinct fixed probabilities strictly between zero and one are reached $\Theta(\sqrt n)$ edges apart. This matches [Wilson's lower bound](https://doi.org/10.1002/rsa.10050) at zero budget.
* **Restart.** Draw independent uniform loopless pairs, counting repetitions. Discard the first edge that exceeds the budget. The expected number of fresh draws through the next failure is bounded uniformly for $n\ge2q$. The expectation includes the randomness of the graph at restart.

The proof controls how long vertices are forced to agree in all optimal colourings. Random placement of leaves separates a binomial shift common to a whole interval of the process. The [proof in Lean](lean/palomar/SparseColours/Solution.lean) starts with the finite word models for both experiments.

## Critical density

[Erdős and Rényi](../../../questions/erdos1960.2.json) ask how many colours a uniform simple graph with $m\sim cn$ edges needs for $c>1/2$. Write $\mu=\mathbb E H$ at zero budget and $c_q=\lim_n\mu/n$, with $c_2=1/2$.

* If $c_{q-1}<c<c_q$, the chromatic number is $q$ with probability tending to one.
* At $c=c_q$, it lies in $\{q,q+1\}$ with probability tending to one. The probability of $q+1$ tends to zero or one exactly when $(m-\mu)/\sqrt n$ tends to $-\infty$ or $+\infty$, respectively.
* Every limit $u\in(0,1)$ occurs at that same density. It occurs precisely for $m$ within $o(\sqrt n)$ of the lower $u$-quantile of $H$.

At $m=\lfloor c_q n\rfloor$ the probability of $q+1$ has positive lower limit. Convergence at this rounding and uniqueness of the centred limit law remain open.

## Extensions

The threshold gain per extra allowed error exceeds $q$ on bounded intervals and approaches $q$ uniformly over chords ending at a large budget. Each subsequential distribution function on the square-root scale extends to an entire function. The rescaled point masses converge locally uniformly to its strictly positive density along the same subsequence. For simultaneous crossing times over a range of palettes and budgets, a small clique gives the optimal error for approximation by an independent binomial delay.

At small fixed positive densities up to $1/8$ edge per vertex, the paper gives a logarithmic rate for growing sublinear budgets and a leading term for fixed budgets. Conditional on failure at a fixed budget, the $q$-core has the least possible excess with probability $1-O(1/n)$. For three colours it typically consists of $r+1$ disjoint four-cliques.

Drawing with replacement moves any fixed interior quantile by $O(1)$ steps. For $r=o(n)$ the mean delay tends to $c_q^2$.

## Companion paper

[Peeling, prediction and extensions of the colouring window](docs/extensions.pdf) · [TeX](docs/extensions.tex)

The companion develops the conditional laws for changing cores, prediction, hypergraph colouring and the minimum cost. The section numbers below refer to that paper.

Section 9 gives a finite test for every sequence. It averages over smaller graphs of minimum degree at least $q$ with explicit weights, without using the unknown thresholds as inputs. On compact positive intervals of $m/n$, the normal test has error $O(n^{-1/2})$ in probability and $O(n^{-1})$ for a crossing mass. A rational version has exponentially small error. The colour search in the test can take exponential time.

### Transition laws and prediction

The successive cores in the reverse edge order yield a joint local limit for several palette transitions. Given the core deletion chain, both scaled point masses and total variation have normal approximation error $O(n^{-1/2})$ outside a set of chains of probability $O(n^{-1})$. The conditional centres remain random.

In a bounded window about the mean, Section 13 gives prediction rules from degrees. Sum only the degrees strictly below $q$, subtracting from each the mean of a $\operatorname{Bin}(n-1,m/\binom n2)$ variable conditioned to be below $q$. A positive sum predicts colourability. At a median count this rule succeeds with probability exceeding one half by a fixed amount. The statistic gives an independent Gaussian summand of each subsequential crossing law. Its variance exceeds $0.056013$ at $q=3$ on the $\sqrt n$ scale.

For a sharper prediction, include edges with both degrees at most $q$ and at least one degree below $q$. The endpoint of lower degree can be peeled first. Section 13 gives a centred correction for these edges that increases the limiting accuracy by a positive amount throughout every bounded window. For $q=3$ the corresponding Gaussian component has variance greater than $0.06597$.

Section 14 represents each subsequential limit by independent Gaussian tree counts. At fixed error $\epsilon$ a finite collection of polynomials of weighted degree $O_q(\epsilon^{-3})$ suffices to predict colourability. The index is advice depending on $n,m$. Evaluation has near-linear cost at bounded densities. This does not supply the advice, a colouring or a refutation. Conditioning on the counts of short cycles, including a fixed girth restriction, changes the colourability probability by $o(1)$.

### Occupation and cost

An estimate on deletion of a star bounds all fixed moments of the time integral of the active fraction studied by [Liu](https://hexagonmath.org/abs/2612.02289v1). The proof applies to fixed arity $k$ and palette $q$, both at least two except $(k,q)=(2,2)$, with independent uniform incidence marks from a fixed permutation subgroup. It covers arbitrary linear budgets of errors, both with and without replacement of the underlying vertex sets.

For the limiting minimum cost $a(d)$ per vertex at average degree $d$ and the threshold $D$ in average degree, the companion gives $a(D+\delta)\ge C\delta^{k/(k-1)}$ for bounded $\delta>0$. The negative log probability of zero cost at a small fixed excess $\delta$ has order $n\delta^2$. In ordinary graph colouring $d_3<4.6865076268$ and $a(4.686508)>1.879\cdot10^{-9}$ for three colours. Section 12 separately derives a cost law of order $\delta/\log(1/\delta)$ for sufficiently large fixed palettes **conditional on the specified inputs** from [Chan](https://hexagonmath.org/abs/2612.04810v1).

## Verification

The [Lean project](lean) proves the main theorem and the extensions in the [statement index](lean/palomar/SparseColours/formalization.yaml). The companion has partial coverage of finite deletion, support, rank and moment inequalities, together with abstract limit criteria under explicit smoothing assumptions. The [statement correspondence](docs/REPORT.md) gives the assumptions and the scope of the checks.

Use Python 3.11 or later, with `python-flint==0.9.0` for the interval certificate, and the [pinned Lean toolchain](lean/lean-toolchain). Keep assertions enabled.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c submission.zip.sha256
python3 -B checks/challenge.py
python3 -B checks/histories.py
python3 -B checks/leaf_crossings.py
python3 -B checks/finite_extensions.py
python3 -B checks/core_counts.py
python3 -B checks/sampling.py
python3 -B checks/cores.py
python3 -B checks/clock.py
python3 -B checks/prediction.py
python3 -B checks/warning_assignments.py
python3 -B checks/score.py
(cd lean && lake build && lake env lake comparator --config=palomar/SparseColours/comparator.json)
python3 -B checks/replay.py
```

The [archive](submission.zip) contains the Lean project at its root. The Challenge imports only Mathlib. It contains the definitions and uses placeholders for the theorems. The [source check](checks/challenge.py) compares the definitions with their separate modules and the theorem headers with the [Solution](lean/palomar/SparseColours/Solution.lean), which imports the proofs independently. The replay takes a trusted local build, audits axiom dependencies and compares fresh exports with Lean, Nanoda and verified Con-Ron.

[Credits](CREDITS.md) identify the research and verification roles.
