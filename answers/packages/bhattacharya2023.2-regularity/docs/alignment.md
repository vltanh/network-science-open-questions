# Verification scope

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/StarDegree/Challenge.lean) · [Solution](../lean/palomar/StarDegree/Solution.lean) · [Dependencies](paper_routes.tsv)

The definitions use the sum of rooted densities in Section 1. Evaluating the centre and leaf integrals and identifying the conjecture in [Example 3.2](https://arxiv.org/abs/2104.07259v2) are manuscript arguments. [He](https://worldresearchstate.com/research/papers/WRS-P012199/v/1/) gives the oscillation bounds and the cutoff. The integral stability inequality uses a separate truncation argument.

The namespace is `StarDegreeChallenge`. The measure is a probability on a measurable space, and `KernelOK` gives measurability and bounds up to product null sets. The endpoint implications work for nonsymmetric kernels. Balance and stability assume symmetry almost everywhere. The classification uses Lebesgue measure restricted to $(0,1]$ and pointwise symmetry, with the implication for small stars valid under the weaker conditions. The formulas extend to $p=0$ using natural subtraction where a statement has no lower bound on $p$.

| Manuscript | Declaration | Scope |
| :--- | :--- | :--- |
| Lemma 1 | `rows` | Measurable degree, integrable rows and unit range |
| Lemma 2 | `brackets` | Essential bounds on the degree |
| Lemma 3 | `envelope` | Profile bounds from the essential degree range |
| Theorem 4 | `endpoints` | Polynomial comparisons at the two essential endpoints |
| Theorem 5 | `quadratic` | Difference of squared degrees bounded by two-star spread |
| Theorem 6 | `cubic` | Cubed degree range bounded by three-star spread |
| Lemma 7 | `constantProfile` | Degree regularity implies star regularity |
| Theorem 8 | `twoStar` | Equivalence for the two-star |
| Theorem 9 | `threeStar` | Equivalence for the three-star |
| Lemma 10 | `positiveMinimum` | Positive essential minimum in a nonregular example |
| Lemma 11 | `crossing` | Polynomial root strictly between two and the number of leaves |
| Lemma 12 | `splitKernel` | Measurability, range and symmetry of a complete bipartite graphon |
| Lemma 13 | `splitDegree` | Degree on either side of the cut |
| Lemma 14 | `splitVaries` | The unbalanced cut gives nonconstant degree |
| Lemma 15 | `splitProfile` | Profile on either side of the cut |
| Theorem 16 | `witness` | Star regularity without degree regularity for four or more leaves |
| Theorem 17 | `classification` | Exact threshold among stars with at least two leaves |
| Lemma 18 | `averaging` | Product and row integrability for functions in the unit interval |
| Lemma 19 | `balance` | Integrated kernel action equals the degree pairing |
| Lemma 20 | `lowerAction` | Row bounds after truncating the degree from below |
| Lemma 21 | `scalarBound` | Scalar comparison for the truncation argument |
| Theorem 22 | `stability` | Mean absolute profile error controls squared deviation from the root mean square degree |

The statement of Theorem 22 accepts any nonnegative $r$ in the unit interval whose square is the degree second moment. The manuscript takes its nonnegative square root. The ratio bound, maximum degree and equality cases, optimality of the constants and further norm estimates are manuscript arguments. The [rational checks](../checks/stars.py) test examples and scalar estimates. Expert review remains open.
