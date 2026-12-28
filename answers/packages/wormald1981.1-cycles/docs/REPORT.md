# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/PseudoCuts) · [Challenge](../lean/palomar/PseudoCuts/Challenge.lean) · [Solution](../lean/palomar/PseudoCuts/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Definitions

In [Defs](../lean/PseudoCuts/Defs.lean) a graph is a matrix of natural numbers. The diagonal is twice the loop multiplicity. `Valid` requires symmetry and even diagonal, and `graphs d` enumerates such matrices of row sums `d` on a finite label type. Parallel copies have no labels. Zero counts for odd total degree make the inequalities valid even then. Probabilities require an even total.

`Vertex` tests boundaries of nonempty sides of size at most half the order. For $n>2R$ and maximum degree at most $R$ this tests ordinary vertex connectivity. The singleton cut fails above the minimum number of distinct other neighbors. Below or at this threshold, a violating side leaves a nonempty exterior after deletion of its neighbors. `CyclicEdge` and `CyclicVertex` use pairs of sides containing cycles. For vertex cuts the exterior must still be cyclic after removing the external neighbors. See Section 2 for the equivalence to Wormald's component definition.

`Cyclic` uses the forest criterion. A nonempty set supporting at least as many edges as vertices has a cycle. Every cycle witnesses the criterion on its vertices, including loops and digons. `Cost` tests all such sets. With minimum degree three, restriction to a cycle cannot increase cost. `Girth` uses the same criterion with unit weights. These graph interpretations explain the definitions used in the comparison.

## Results

Each probability estimate in the numbered statements means an inequality on integer counts. In particular $O_{R,k}(1/n)$ means there exist constants $C,N$ valid for every degree vector in the range with $n\ge N$, such that $n$ times the exceptional count is at most $C F(\mathbf d)$.

| Manuscript | Library declaration in `PseudoCuts` | Proof | Comparison target |
| --- | --- | --- | --- |
| Lemma 1 | `predict` | Count distinct neighbors on a smaller side | Library |
| Lemma 2 | `switch` | Split one residual edge into edges with prescribed endpoints | Yes |
| Lemma 3 | `envelope` | Normalize row sums by degree factorials and induct on the even total | Yes |
| Lemma 4 | `few_crowded` | Bound fixed multisets by successive subtraction | Library |
| Lemma 5 | `few_narrow` | Fix all crossing edges, split the matrix and compare factorials | Library |
| Theorem 6 | `transfer` | Exclude small dense sets and bounded cuts with large sides | Yes |
| Corollary 7 | `regular` | Saturating the distinct degree forces simplicity | Yes |
| Theorem 8 | `lowThreshold` | Mark the unique low loop and bound the expected row deficit | Yes |

The [audit](../lean/scripts/Audit.lean) covers all library proofs. The [comparison](../lean/palomar/PseudoCuts/comparator.json) uses the namespace `PseudoCutsChallenge`. Section 6 combines the regular count bounds with external enumeration formulas. The elementary translations to asymptotic notation, external formulas and numerical limits are outside the comparison.

## Finite checks

[graphs.py](../checks/graphs.py) enumerates symmetric matrices once each. It checks the pairing multiplicity identity and the incidence estimates for nondecreasing degree vectors of order at most four with entries at most five and even sum. With all degrees at least three it compares cut tests to component searches, generates cycle vertex sets independently and checks injectivity of low-loop marks. Examples of larger order include irregular vectors and cubic graphs. Direct edge-copy deletion checks the edge condition through order four with at most eight edges and in a cubic example obtained by expanding a vertex of the cube to a triangle.

On a longer prism the loop, double edge and triangle examples have cyclic thresholds one, two and three respectively. On the expanded cube the cyclic edge threshold is three while no vertex deletion leaves two cyclic components. Thus small orders require care. A loop of cost three alongside a digon of cost two illustrates why ordinary girth is insufficient with unequal degrees.

## Prior work

[Wormald (1981)](https://doi.org/10.1016/S0095-8956(81)80021-4) gives the definitions on pages 156 and 157 and poses the extension on page 166. His equation (1.3) gives the simple regular girth factor. [Wormald (1999)](https://doi.org/10.1017/CBO9780511721335.010) treats cyclic cuts in the pairing model in the proof of Theorem 2.12 on page 255. His Theorem 3.3, attributed there to Janson, supplies regular contiguity. This transfers an event of probability tending to one but does not give the same rate or preserve intermediate limiting probabilities.

[Greenhill and McKay (2013)](https://doi.org/10.1137/130913419) count uniform matrices for prescribed degrees and allowed multiplicities. See [Theorem 1.1 and Corollary 1.2](https://arxiv.org/abs/1303.4218v2). [Benjamini, Kozma and Wormald, Lemma 5.3](https://arxiv.org/abs/math/0610459) give expansion for the pairing model with minimum degree three and an upper degree restriction. The direct proof here uses a polynomial counting bound and handles fixed small sides separately.

Searches on 28 December 2026 included citation chains from Wormald and Greenhill and McKay, arXiv, GitHub, Lean community discussions, Palomar, Zenodo and DataCite. No treatment of the full uniform quantitative statement for irregular vectors was located.
