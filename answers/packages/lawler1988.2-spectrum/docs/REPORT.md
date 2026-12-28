# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/FiniteSpectrum) · [Challenge](../lean/palomar/FiniteSpectrum/Challenge.lean) · [Solution](../lean/palomar/FiniteSpectrum/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Model

In [Defs](../lean/FiniteSpectrum/Defs.lean), a kernel acts on real functions on a finite type. `Stationary` requires a strictly positive probability, monotonicity, preservation of constants, linearity and invariance of that probability. For a binary indicator `g`, `energy P μ g g` is its stationary outward flow and `spread μ g` its variance. The predicate `exactCut` requires the inequality at every cut and an attaining indicator with strictly positive variance.

The predicate `Green` states the zero row sums and the normalized column equations for $I-P$. The theorem `kemeny` assumes these identities. The lemma `disk` uses a list of real and imaginary parts and the reciprocal trace inequality. The manuscript constructs the Green matrix from invertibility and applies the trace identities with algebraic multiplicities.

The type `Sites d l` is the disjoint union of a clock of length `d` and a terminal block of size `l`. The parameter `d` is the manuscript's $m$ in the clock constructions. The predicate `forgets` says an iterate sends every real function to a constant. In `mode P μ a x y` a pair of mean-zero functions, at least one nonzero, solves the real and imaginary parts of the eigenvalue equation of $a(I-P)$ at $x+iy$. Theorem 20 constructs the matrix and law with the required cut ratio and gives the eigenvalue equivalence for every $x,y$.

## Correspondence

The comparator uses `FiniteSpectrumChallenge`. The [audit](../lean/scripts/Audit.lean) checks the library and Solution. The declarations below belong to `FiniteSpectrum`.

| Manuscript | Declaration | Argument |
| --- | --- | --- |
| Lemma 1 | `spanBound` | Control the cut functional by the range of a test function |
| Theorem 2 | `traceLower` | Sum the singleton inequalities |
| Lemma 3 | `column` | Apply the strict maximum principle to a Green column |
| Lemma 4 | `greenSpan` | Compare two rows on a set with the Green trace |
| Theorem 5 | `kemeny` | Bound the reciprocal cut ratio by the Green trace |
| Lemma 6 | `disk` | Locate a reciprocal spectral point from the trace bound |
| Lemma 7 | `finiteTime` | Sum the cut functional until the chain forgets its start |
| Lemma 8 | `clockForgets` | Follow a pair of clock positions into the terminal block |
| Lemma 9 | `ageStationary` | Verify the truncated geometric stationary law |
| Theorem 10 | `ageCut` | Compute the exact conductance of the age chain |
| Theorem 11 | `prescribed` | Realize an interior conductance and scale by interpolation |
| Theorem 12 | `escape` | Make the scale exceed an arbitrary bound at fixed conductance |
| Lemma 13 | `clockStationary` | Check uniform stationarity by summing the transitions |
| Lemma 14 | `clockCut` | Evaluate the initial block and its flow |
| Theorem 15 | `clockExpansion` | Exhibit a uniform chain with small expansion and finite forgetting time |
| Theorem 16 | `clockMinimum` | Bound every nontrivial cut of the uniform clock |
| Theorem 17 | `clockExact` | Compute the exact conductance of the balanced uniform clock |
| Theorem 18 | `spectralPoint` | Identify the complex spectrum on the mean-zero space after finite forgetting |
| Lemma 19 | `restartUnit` | Check the independent restart endpoint |
| Theorem 20 | `realize` | Realize the prescribed singleton spectrum in dimension d |

The measurable-space argument at zero conductance, spectral trace identities, hitting-time interpretation, scaling of jump rates, interpretation of extrema over the class of finite chains and interpolation under the uniform law are manuscript arguments. The comparison with earlier work uses the cited papers.

## Verification

The Challenge contains proof placeholders. The library and Solution use only standard Lean axioms. [Replay](../checks/replay.py) checks exports with Lean, Nanoda and verified Con-Ron. The [exact checks](../checks/spectrum.py) test the age and clock families, independent restart, interpolation, the skip-free construction, directed cycles and asymmetric transitions on a triangle. They invert the normalized matrix, compare the inverse trace with a characteristic polynomial coefficient and check both orientations of every proper cut.
