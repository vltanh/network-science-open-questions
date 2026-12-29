# Susceptibility and the tilted coefficient limit

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ShortcutLaw/Challenge.lean) · [Solution](../lean/palomar/ShortcutLaw/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The statements use `ShortcutLawChallenge` and the proofs use `ShortcutLaw`. The index starts at zero in Lean. For each positive order the code uses `n+1` in the natural numbers and `N n` in the reals. The series `kernel F c s` is $R=c\exp(sF)$ and `mass F T n` is the coefficient of degree $n+1$ of $F(T)$. The intensity is `s` and `I` gives the rate. The structure `Estimates` encodes continuity, a positive Gaussian bound and the uniform Taylor errors in equation (6). The real function `phase` vanishes off the integration interval.

| Result | Declaration | Interpretation |
| :--- | :--- | :--- |
| Lemma 1 | `atZero` | Substitution at a series with zero constant preserves the constant term. |
| Lemma 2 | `peel` | Removing the constant term reduces the substitution order by one. |
| Lemma 3 | `step` | The coefficient identity for the induction follows by differentiating a product. |
| Theorem 4 | `lagrange` | Lagrange inversion for a formal power series evaluated at an implicit argument. |
| Lemma 5 | `derivativeKernel` | The compound Poisson kernel satisfies the exponential derivative identity. |
| Theorem 6 | `compound` | Multiplying the rooted mass by size and intensity gives a compound Poisson diagonal coefficient. |
| Theorem 7 | `pole` | A transverse crossing yields the susceptibility pole. |
| Lemma 8 | `expansion` | The cubic error vanishes on the inverse square root scale. |
| Lemma 9 | `pointwise` | The rescaled truncated integrands converge at each real argument. |
| Theorem 10 | `gaussian` | Gaussian domination gives the normalized integral limit. |
| Theorem 11 | `tilted` | Tilted Fourier inversion yields the local size asymptotic along a parameter sequence. |

The pole calculation assumes continuity of the local mean and a positive derivative of the reproduction mean at its crossing. The sequence theorem assumes the formal equation, the tilted Fourier identity, the estimates and the parameter limits. It proves the coefficient limit using a change of variables and dominated convergence, with the Gaussian integral supplied by Mathlib.

The lattice input, verification of these hypotheses, passage from convergent sequences to a uniform estimate, expansion of the rate, finite coupling, convergence of expectations and giant component argument are in the manuscript. These parts lie outside the comparator.
