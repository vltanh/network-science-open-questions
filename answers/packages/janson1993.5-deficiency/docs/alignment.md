# Formal statements and scope

The [Challenge](../lean/palomar/DeficiencyTime/Challenge.lean) and [Solution](../lean/palomar/DeficiencyTime/Solution.lean) use the namespace `DeficiencyTimeChallenge`. The library is under [DeficiencyTime](../lean/DeficiencyTime). [Proof dependencies](paper_routes.tsv) use labels in the [manuscript](paper.pdf).

In Theorem 1 the history type is finite. The function `first` means $D_m>d$ and $D_s\le d$ at every earlier index. The permutation acting on histories can depend on the marked edge position. In Lemma 2, `remaining` records the post-pruning contribution for a nonloop, a cubic loop and a loop at higher degree. For a cubic loop $b$ is the neighbor's degree. At higher degree $b$ contributes equally on both sides and can be any integer at least three.

Theorem 5 assumes a decomposition of each history's exposed weight over kernels and eligible edges. It requires a common summed decoration weight $p(K)Z$ for each eligible edge at kernel $K$. The finite identity allows arbitrary real weights.

| Manuscript | Declaration | Scope |
| --- | --- | --- |
| Theorem 1 | `reverseHit` | Permuting the last position gives the finite identity for weighted first crossings. |
| Lemma 2 | `dropLaw` | The post-pruning degrees give loss at most two and the exact tests for each positive loss threshold. |
| Lemma 3 | `meanCount` | The weighted sum of the two families equals the sum of their cardinalities times their respective common means. |
| Lemma 4 | `splitPath` | A mark among path edges splits the internal vertices into two ordered sequences. |
| Theorem 5 | `crossingLaw` | A common decoration weight factors out of the sum of eligible edge counts under the stated decomposition. |
| Lemma 6 | `shift` | Successive tree-power shifts preserve unit limits for the normalized coefficients. |
| Lemma 7 | `localLimit` | Convergence of the displayed static factors implies convergence of the normalized ordinary crossing mass. |
| Lemma 8 | `exhaust` | Local absolute error and a tail bound for the target control global absolute error for finite subprobabilities. |
| Lemma 9 | `ratio` | The normalized ratio of the two mean counts converges under the displayed limits. |
| Lemma 10 | `reciprocal` | A quadratic cumulative bound gives a linear bound on the truncated reciprocal moment. |
| Theorem 11 | `moments` | The derivative recursion and the initial coefficient limits imply the mixed moment product. |
| Lemma 12 | `average` | Common diagonal and off-diagonal moments give the second moment of the sum. |
| Lemma 13 | `depth` | The one-branch recursion stays in the specified interval with a geometric error bound. |
| Theorem 14 | `survive` | The limiting probability in the four-branch recursion is the fourth power of the time fraction. |
| Theorem 15 | `rectangle` | Differences of capped marginal means control rectangle probabilities for coupled ordered vectors. |

## Limits of the formal results

The coefficient limits apply to arbitrary sequences. In Lemma 7 the inputs are $m/n$, the scaled time, the mean eligible count, the normalized static mass and the normalized coefficient ratio. Lemma 9 uses $B_1$, $r B_2$ and $r/n^{1/4}$. Lemma 10 assumes the quadratic bound through the specified cutoff. Theorem 11 uses the recursive operator `derivatives` and assumes the leading coefficient limit at each pair of initial indices.

For Theorem 14 the arm parameter is the earlier time divided by the terminal time. Theorem 15 holds on any finite sample space with nonnegative weights and any finite index type. Each coordinate is capped one unit above its rectangle threshold.

The graph reduction, pairing enumeration, coefficient formula and use of the fixed-time estimates of Janson, Knuth, Łuczak and Pittel are manuscript arguments. The joint law, overshoot asymptotic, convergence of the marked kernel and rooted tree volumes, and identification of the process limit use the manuscript's probability arguments. The [finite checks](../checks/verify.py) compare coefficients with direct enumeration.
