# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/PivotClock/Challenge.lean) · [Solution](../lean/palomar/PivotClock/Solution.lean) · [Proof dependencies](paper_routes.tsv)

In namespace `PivotClock`, `series` and `slope` use coefficients indexed from zero up to an exclusive bound. Take that bound to be $d+1$ for the regular model. The formal time derivative uses arbitrary real extensions of the paths at an interior differentiability point. The symbol $H$ in the characteristic calculation denotes the clock. Its window increments form the sequence `H` in the sum and stopping statements.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `transport` | Pointwise chain rule on a moving argument for a finite polynomial. |
| Lemma 2 | `initial` | Derivative estimate for integer degree and $0\le h\le d/2$. |
| Lemma 3 | `lowTilt` | Penalty at a small pivot degree. |
| Lemma 4 | `highTilt` | Penalty at a large pivot degree. |
| Lemma 5 | `localCost` | Simultaneous time and derivative estimates. |
| Lemma 6 | `windowBound` | Integrated estimates on a measure space satisfying (9). |
| Lemma 7 | `sumBound` | Geometrically scaled sum over an arbitrary finite range, including the empty range. |
| Theorem 8 | `clock` | Exclusion of the low-mass stop and the absolute error bound given the windows, balance and residual estimate. |

The functions `negTilt`, `posTilt`, `pen` and `debit` represent $U,V,E,D$. At $k=0$ the exponent in `debit` uses truncated subtraction, so the factor multiplied by zero is one. A `Window` consists of a measure space and functions satisfying the pointwise bounds, integrability, the defining equalities and the integral inequalities. Restricting the underlying set to the clock interval gives the pointwise version of the bounds used here.

The main graph assertion uses separate manuscript arguments for the pairing drift and concentration, the characteristic integral and its differentiation, the realisation of the windows, the Poisson extension, and the reflected system at fixed degree. The formal stopping theorem takes the derivative balance and windows as inputs. It has no graph probability conclusion.
