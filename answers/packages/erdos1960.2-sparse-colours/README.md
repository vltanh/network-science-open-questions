# The square-root window for colouring sparse random graphs

[Main paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Statement correspondence](docs/REPORT.md) · [Challenge](lean/palomar/SparseColours/Challenge.lean) · [Comparator](lean/palomar/SparseColours/comparator.json)

[Erdős and Rényi](../../../questions/erdos1960.2.json) use a uniform simple graph $G_{n,m}$ with exactly $m\sim cn$ edges. In a uniform order of all possible edges let $H_q$ be the first index where $q$ colours fail, $\mu_{n,q}=\mathbb E H_q$ and $c_q=\lim_n\mu_{n,q}/n$ for $q\ge3$. Set $c_2=1/2$. The fixed-edge chromatic law depends on the position relative to these thresholds.

* If $c_{q-1}<c<c_q$, the chromatic number is $q$ with probability tending to one.
* At $c=c_q$ only $q$ and $q+1$ have asymptotically significant probability. **No value depending on $c$ alone works here.** The probability of $q+1$ tends to one exactly when $(m-\mu_{n,q})/\sqrt n\to+\infty$, and to zero exactly when this quantity tends to $-\infty$.
* Every probability $u\in(0,1)$ occurs at this same density. It occurs exactly when $m$ differs by $o(\sqrt n)$ from the lower $u$-quantile of $H_q$. The variance of $H_q$ has order $n$ and fixed interior quantile gaps have order $\sqrt n$.

The mean satisfies $\mu_{n,q}\le c_qn+O_q(\sqrt n)$. At the particular rounding $m=\lfloor c_q n\rfloor$, the probability of $q+1$ has positive lower limit. **Its limit at that rounding remains undetermined**, as does a unique limiting law about the mean.

## The width question

[Liu, Section 8](https://hexagonmath.org/pdf/2612.02289v1#page=20) asks whether the transition has width of order $\sqrt n$ and whether the mean lifetime from the last feasible graph is bounded after discarding the failing edge. The answer to both is yes. The lifetime uses independent loopless draws. A uniform estimate for increasing weights gives an exponential moment for occupation at the crossing level. It yields a variance bound and a Gaussian upper bound for late failures. Inserting an edge with an isolated endpoint moves the crossing test between successive sizes.

For every budget of at most $Rn$ monochromatic edges, the first failure index in the simple process has variance of order $n$. Each index a bounded multiple of $\sqrt n$ from its mean has mass of order $1/\sqrt n$. On the late side, out to a small linear distance, the mass at $m+1$ lies between $b e^{-Bz^2}/\sqrt n$ and $B e^{-bz^2}/\sqrt n$ with $z=(m-\mu)/\sqrt n$. The coefficients depend only on $q,R$. The failure density $c_q(s)$ at budget $\lfloor sn\rfloor$ satisfies $t-s\le c_q(t)-c_q(s)\le B(\sqrt t-\sqrt s)$ for $0\le s\le t\le R$.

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

For the limiting minimum cost $a(d)$ per vertex at average degree $d$ and the threshold $D$ in average degree, the draft gives $a(D+\delta)\ge C\delta^{k/(k-1)}$ for bounded $\delta>0$. The negative log probability of zero cost at a small fixed excess $\delta$ has order $n\delta^2$. In ordinary graph colouring $d_3<4.6865076268$ and $a(4.686508)>1.879\cdot10^{-9}$ for three colours. Section 12 separately derives a cost law of order $\delta/\log(1/\delta)$ for sufficiently large fixed palettes **conditional on the specified inputs** from [Chan](https://hexagonmath.org/abs/2612.04810v1).

## Verification

The [Lean project](lean) proves the [numbered statements](lean/SparseColours/ArticleDefs.lean) in the main paper, including the fixed-edge laws and limits. The companion has partial coverage of finite deletion, support, rank and moment inequalities, together with abstract limit criteria under explicit smoothing assumptions. The [statement correspondence](docs/REPORT.md) gives the assumptions and the scope of the checks.

Use Python 3.11 or later, with `python-flint==0.9.0` for the interval certificate, and the [pinned Lean toolchain](lean/lean-toolchain). Keep assertions enabled.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/histories.py
python3 -B checks/leaf_crossings.py
python3 -B checks/cores.py
python3 -B checks/clock.py
python3 -B checks/prediction.py
python3 -B checks/warning_assignments.py
python3 -B checks/score.py
(cd lean && lake build)
python3 -B checks/replay.py
```

The [archive](submission.zip) contains the Lean project at its root. The challenge uses statement placeholders. The [solution](lean/palomar/SparseColours/Solution.lean) imports the proofs independently. The replay takes a trusted local build, audits axiom dependencies and compares fresh exports with Lean, Nanoda and verified Con-Ron.

[Credits](CREDITS.md) identify the research and verification roles.
