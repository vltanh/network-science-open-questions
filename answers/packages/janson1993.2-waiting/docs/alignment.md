# Formal statements and scope

[Manuscript](paper.pdf) · [Definitions](../lean/ExcessClock/Defs.lean) · [Challenge](../lean/palomar/ExcessClock/Challenge.lean) · [Solution](../lean/palomar/ExcessClock/Solution.lean)

## Definitions and hypotheses

The [question](https://doi.org/10.1002/rsa.3240040303) is about a stopping time in the multigraph process. The sequences `clean` and `live` are the coefficient recurrences $e_r,k_r$ of Section 2. Their quotient `ratio` is $f_r$. The mass `atom j` belongs to threshold $j+2$. Its tail includes exactly the indices $j$ with $r<j+2$ when the observed excess is $r$. The separate term `q` is the mass at infinity.

Theorem 4 treats a fixed time $m$ on any finite weighted set. For $a$ in that set, the arrays `T a`, `C a`, `R a m` and `M a j` correspond to the game time, first loss of cleanliness, current excess and hitting time of excess $j+2$. The definitions `tail`, `filtered` and `expected` use ordinary finite sums weighted by $w$. No sign or normalization condition is needed for these linear identities. The hypothesis `ht` is the tail identity (3) and `hr` expresses the threshold equivalence at times before $C$. Theorem 5 uses these hypotheses at every time. The variable `capped C M j` takes the pathwise minimum. In the game, the finite outcome set consists of endpoint sequences through $\lfloor 3n/2\rfloor+1$, and the excess times may be censored at that horizon.

The sequence `u` is the gamma ratio $u_r$ for positive integer $r$. The sequence `coeff` starts at one and uses the ratio defining $a_{j+1}/a_j$ in Section 3. The series `correction` is $B_*$. Theorems 10 and 11 use `scaled n x` for $(2x-n)n^{-2/3}$ and `late n` for $n^{3/4}$. Division by zero in Lean makes the scale zero at $n=0$, which has no effect on the limit.

## Correspondence

Declarations lie in `ExcessClock`. The comparison statements use `ExcessClockChallenge`. The [dependencies](paper_routes.tsv) refer to the manuscript labels.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `ratios` | The ratio of clean history coefficients starts at one and has the stated rational recurrence. |
| Lemma 2 | `massLimit` | The limiting mass is five pi over eighteen by Euler's sine product. |
| Lemma 3 | `thresholds` | The masses at finite thresholds are nonnegative with an explicit bound and have the required tail sums. |
| Theorem 4 | `splitLaw` | The tail identity and the excess comparison before the clean stopping time give the exact mixture law on finite weighted paths. |
| Theorem 5 | `splitMean` | Summation over time yields the mean as a mixture of clean and capped means. |
| Lemma 6 | `meanStep` | The critical means defined by gamma values satisfy a rational recurrence. |
| Lemma 7 | `term` | Each threshold mass times half the critical mean is an explicit multiple of a hypergeometric coefficient. |
| Lemma 8 | `majorant` | Threshold masses times the cube root of the threshold are summable. |
| Theorem 9 | `coefficientSum` | The hypergeometric series is summable and the weighted critical means sum to the correction. |
| Theorem 10 | `transfer` | A dominated family of capped means yields the duration limit through the critical term. |
| Theorem 11 | `duration` | Finite weighted paths satisfying the survival identity, threshold comparison, mean limits and growth bound obey the expansion. |

## Limits of the formal results

Theorem 10 takes a convergent mean decomposition, a centered limit for the late mean with arbitrary constant $c$, the centered limit $u_{j+2}$ at each fixed threshold, and a common bound proportional to $(j+2)^{1/3}$. It proves the limit for the centered game mean divided by $n^{2/3}$. Theorem 11 derives the mean decomposition on an arbitrary family of finite path spaces using the hypotheses of Theorem 5.

The identification of the coefficients with multigraph histories, the deterministic cap, verification of the limiting estimates for the actual edge process, evaluation of $B_*$ by special functions and distributional consequences on the late and critical scales are manuscript arguments. The Lean conclusion is conditional on the explicitly displayed hypotheses.
