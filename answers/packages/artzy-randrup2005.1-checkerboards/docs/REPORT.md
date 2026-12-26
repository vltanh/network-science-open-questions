# The source question and the Lean statements

[Artzy-Randrup and Stone](https://doi.org/10.1103/PhysRevE.72.056708), §III, p. 056708-2, allow either checkerboard orientation on any pair of rows and columns. Section IV gives the holding probability in equation (6) and conjectures the unrestricted maximum $(N/2)^4$ on p. 056708-4. No parity restriction is stated. Note [24] on p. 056708-7 counts legal proposals for matrices with a forbidden diagonal.

[Moon and Moser](https://doi.org/10.4153/CMB-1962-002-0) define the directed four-cycle in a bipartite tournament on p. 5. Equations (1)–(4) and Theorem 1 on pp. 6–7 give the sharp bound with the odd adjustments. Encoding each directed edge as a binary entry gives the rectangular theorem of the [manuscript](paper.pdf).

## The object counted

[Definitions](../lean/Checkerboards/Defs.lean) take a matrix `M` and an allowed-cell mask `G` on the row and column index sets. `forward G M i j` counts columns displaying the ordered pair $(1,0)$ on the selected rows with both cells allowed. The opposite orientation uses disjoint columns. Choosing one of each gives exactly one checkerboard, and every checkerboard on those rows determines such a choice. `pairs` sums the products for $i<j$ so that each rectangle contributes once. Switching changes exactly its four entries, which identifies the rectangle uniquely from the resulting neighbor.

`allCells` allows every entry. `offDiag` uses the same index set for rows and columns and requires the row and column labels of every changed cell to differ. Diagonal entries can therefore be fixed at zero. For directed networks the model permits both opposite arcs. [Roberts and Coolen](https://doi.org/10.1103/PhysRevE.85.046103), §II.C, equations (8)–(10), count square swaps and triangle swaps separately. Only square swaps are counted here.

## Correspondence

The [metadata](../lean/palomar/Checkerboards/formalization.yaml) links each target in [Solution](../lean/palomar/Checkerboards/Solution.lean) to its statement.

| Statement | Proof and scope |
|:---|:---|
| `floor_formula`, `masked` | [Arithmetic](../lean/Checkerboards/Arithmetic.lean) proves the single-pair loss. [Counting](../lean/Checkerboards/Counting.lean) sums it by column. Theorem 1 uses any upper bound $q$ on common allowed columns. If $q=0$, the defect vanishes and natural subtraction in $q-1$ is harmless. |
| `rectangle`, `rectangle_attained`, `rectangle_equality` | [Counting](../lean/Checkerboards/Counting.lean) proves the upper bound of Theorem 2. [Construction](../lean/Checkerboards/Construction.lean) counts the balanced example. [Structure](../lean/Checkerboards/Structure.lean) proves the split criterion for $m,n\ge2$. |
| `stability` | [Stability](../lean/Checkerboards/Stability.lean) chooses a pivot row minimizing edits to copies and complements. Theorem 3 does not require the resulting row or column division to be balanced. |
| `loopless_gap` | [Mixed](../lean/Checkerboards/Mixed.lean) proves Lemma 4. A mixed pair of rows forces at least $N-2$ mixed pairs for $N\ge5$. |
| `loopless`, `loopless_attained`, `loopless_equality` | [Construction](../lean/Checkerboards/Construction.lean) and [Loopless](../lean/Checkerboards/Loopless.lean) prove Theorem 5. The exact maximum applies for $N\ge4$. Lean proves the split criterion for $N\ge6$. |

The second unrestricted maximum, the small-order equality argument, the equivalent description by minority sets, and the probability and spectral calculations are in the manuscript. The spectral comparison uses the same set of moves and the same component. A forbidden diagonal can leave several components with the same margins.

## Independent checks

[The rectangle check](../checks/rectangles.py) enumerates the legal rectangles directly. It tests every masked binary configuration of size $3\times3$ by treating a forbidden cell as a third symbol. It compares the unrestricted second maximum and the edit bound with direct enumeration on small rectangles. For the forbidden diagonal it tests all off-diagonal choices at orders four and five, comparing the maximizers with independently generated balanced divisions. Larger examples test the constructions, probability formulas and mixed-pair estimate.
