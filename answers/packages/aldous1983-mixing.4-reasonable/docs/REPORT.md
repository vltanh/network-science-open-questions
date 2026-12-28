# Formal scope

[Aldous, p. 271](https://doi.org/10.1007/BFb0068322) asks for a natural condition for polynomial mixing. The [manuscript](paper.pdf) uses independent increments on the symmetric group, one per step. On a general finite group it gives a comparison and converse for balanced words. The [challenge](../lean/palomar/ShuffleCriterion/Challenge.lean) states the finite results.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `propagation` | The squared displacement on a cyclic time extension costs at most the square of the word length times the maximum letter cost. |
| Lemma 2 | `variance` | Mean squared deviation from one step is exactly the decrease in energy. |
| Lemma 3 | `cylinder` | The mean displacement on the trajectory padded with zero is twice the initial energy. |
| Theorem 4 | `contraction` | Robust balanced length $L$ contracts squared norms of mean-zero functions by a factor of four after $T\ge 8L^2/\eta$ positive steps. |
| Theorem 5 | `mixing` | With $4^b\ge16\lvert G\rvert$, the distance at $bT$ is at most $1/8$. |
| Theorem 6 | `necessary` | Distance at most $1/4$ at positive time $t$ forces balanced length at most $2t$ after any deletion of mass less than $1/(4t)$. |
| Theorem 7 | `cards` | Robust ordinary diameter $D$ with both parities gives balanced length $4nD+2$. |
| Theorem 8 | `localSwap` | A relative swap with robust reachability on ordered pairs gives balanced length $(2D+2)n$. |

## Interpretation

`Word A g z k` records an expression tree, with product $g$, exponent sum $z$ and number of letters $k$. Inverting a tree reverses the signed word and negates each sign. `Diameter` uses ordinary lists. `Both` asks for moves whose relative permutation has negative sign. `Spread` quantifies over all ordered pairs of distinct positions in the action of permutations on a finite type. Cards are numbered starting at zero.

`Large` uses a strict inequality on the total discarded probability. `Robust` permits a different expression for every target and retained set. `step` advances a mass function by a right increment, `walk` starts at the identity and `tv` computes half the sum of absolute differences from uniform. The sequence of laws may vary with the deck size. The finite bounds $1/8$ and $1/4$ bracket the threshold $1/(2e)$ in the paper.

The asymptotic equivalence, parity necessity, shorter commutator bound, partition test, example, subgroup and sampling criteria, and continuous-time discussion are manuscript deductions. The [proof routes](paper_routes.tsv) concern the numbered statements. The finite Lean results have no dependency on an external diameter theorem.

## Evidence and checks

[Diaconis and Saloff-Coste, Section 3](https://doi.org/10.1214/aop/1176989013) give comparisons for symmetric probabilities. [Ore, Theorem 1](https://doi.org/10.1090/S0002-9939-1951-0040298-4) gives the commutator representation. [Helfgott and Seress](https://doi.org/10.4007/annals.2014.179.2.4) give the published quasipolynomial diameter bound.

The reduction to inverse-polynomial escape from proper subgroups and the odd coset uses the external preprint of [Bucić, He and Kučerák, Theorem 1 and its following paragraph](https://hexagonmath.org/2612.04299v2). Its [Palomar record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-21-000038-v1.json) points to [formal statements](https://github.com/mbucic4/polynomial-diameter-palomar/blob/9834e442632fb44b1041533d8567e115e70bf31a/Challenge.lean) including the symmetric group. The external proof has not been replayed in this package. Priority of the comparison for arbitrary shuffle laws remains open to review.

The [computational checks](../checks/shuffles.py) enumerate all supports in $S_2$ and $S_3$, all normalized nonzero weight vectors with entries in $\{0,1,2\}$ before normalization, signed and ordinary distances, subgroup escape and strict deletion thresholds. They check the converse at the first qualifying time through step nine, the cyclic energy identity through step six and the retained matching construction for deck sizes four and six.
