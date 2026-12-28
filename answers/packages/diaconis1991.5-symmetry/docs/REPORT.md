# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/OrbitCuts) · [Challenge](../lean/palomar/OrbitCuts/Challenge.lean) · [Solution](../lean/palomar/OrbitCuts/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Data

The path estimates use a finite vertex type $X$, finite nonempty edge type $E$ and a class function $o:E\to I$. The input array $R(x,y,e)$ gives the expected usage of $e$ for a fixed ordered endpoint pair. The cut hypothesis bounds the separation indicator by total usage on the cut. In a graph, use $p(x)=\deg(x)/(2|E|)$ and the crossing edges for $T$. Then $|T|/(2|E|p(S))$ is the crossing count divided by the volume of $S$.

The walk relation records steps of an exact length, including returns. Simultaneous Hamming steps may use different coordinates in the two alphabets. The extra steps leave the first factor fixed. A separate integer sequence model treats binomial convolution for walks on Cartesian products.

## Correspondence

The [audit](../lean/scripts/Audit.lean) checks the library and Solution. The comparator checks declarations in the OrbitCutsChallenge namespace.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `invariant` | Preserve expected load under a change of endpoint variables. |
| Theorem 2 | `orbitBound` | Bound a cut using the ratio of total load to share in each class. |
| Theorem 3 | `shareBound` | Use a common first moment bound and a lower bound on class sizes. |
| Lemma 4 | `hamming` | Construct a prescribed-length Hamming walk. |
| Theorem 5 | `diameter` | Prove the exact diameter of a product with simultaneous Hamming steps. |
| Lemma 6 | `oddWalk` | Bound the period by an odd closed walk length via signed displacement. |
| Lemma 7 | `cancel` | Cancel a binomial convolution factor with constant term one. |
| Theorem 8 | `separate` | Distinguish walk sequences by short odd and even coefficients. |
| Theorem 9 | `parameters` | Choose alphabet sizes realizing the degree ratio and approaching the cut limit. |
| Lemma 10 | `halfCut` | Evaluate the half-coordinate estimate using the degree relation. |
| Lemma 11 | `rigid` | Bound the cut ratio under the dense complement inequalities. |
| Lemma 12 | `copies` | Choose a copy count and second alphabet size for a fixed first alphabet. |
| Lemma 13 | `mode` | Bound the transition eigenvalue in each nonconstant mode. |
| Theorem 14 | `indicator` | Deduce a cut bound from an eigenfunction expansion of the indicator. |

## Verification boundary

Theorems 2 and 3 take a crossing condition and class data. Their application uses shortest paths between independent stationary endpoints. The proof that uniform geodesics satisfy these conditions and yield strictness by the diagonal event is in the manuscript.

Theorem 5 supplies the diameter. Lemma 6 takes an integer displacement and a winding number. Theorem 8 separates binomial convolutions under parity and positivity hypotheses. The manuscript interprets these data on blowups of cycles, counts common neighbors and identifies the full edge orbits. It counts neighbors crossing a coordinate cut and passes from the finite estimates to the infimum.

Lemma 13 concerns scalar bounds on the two eigenvalues making up a mode. Theorem 14 uses an explicit expansion of a cut indicator. The spectral decomposition by product coordinates, the examples with exact conductance and the construction of rigid graphs are manuscript arguments.

The [checks](../checks/orbits.py) enumerate cuts, test walks of prescribed lengths, form Cayley generators at the origin, count walks on products with repeated proportions and verify parameter and eigenvalue formulas.

## Sources

[Diaconis and Stroock, Section 3](https://doi.org/10.1214/aoap/1177005980) define conductance on p. 52 and discuss symmetry on pp. 55–56. [Aldous, equation (3.4) and Lemma 3.1](https://www.stat.berkeley.edu/~aldous/Papers/me30-scan.pdf) uses an external vertex boundary. [Babai and Szegedy](https://doi.org/10.1017/S0963548300000031) give a local expansion estimate normalized by cardinality. [Chung, Section 7.2](https://doi.org/10.1090/cbms/092) treats edge and vertex transitivity. [Theorem 2 of the UCSD notes](https://fanchung.ucsd.edu/teach/262/09/Cheegerconstantandsymmetricgraphs.pdf) uses independent degree-weighted endpoints. [Mokhtar and Zhou, Section 6](https://arxiv.org/abs/1602.07374v2) discuss invariant routings and orbit loads in the edge forwarding problem.
