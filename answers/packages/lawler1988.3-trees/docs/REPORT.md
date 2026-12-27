# Formal statements and proof coverage

[Manuscript](paper.pdf) · [Definitions](../lean/LevelGrowth/Defs.lean) · [Challenge](../lean/palomar/LevelGrowth/Challenge.lean) · [Solution](../lean/palomar/LevelGrowth/Solution.lean) · [Metadata](../lean/palomar/LevelGrowth/formalization.yaml)

## Interpretation

[Lawler and Sokal](https://doi.org/10.1090/S0002-9947-1988-0930082-9), §5, pp. 572, 575 and 576, consider countable rooted graphs with uniformly bounded numbers of parents and children. A sub-Cayley tree allows the descendant tree at each vertex to embed as a rooted subtree with the original root. Their Example 3 uses words avoiding prescribed factors. Reversing the order of the letters changes left extension into right extension.

A `WordTree` lists the words of each length in a finite set. Its root is the empty word. Removing the first letter gives the parent. The `trim` field permits deletion at the other end. Thus factors are admitted and the descendants of $u$ are precisely the admitted words $vu$. The formal `SubCayley` predicate asks for an injective map on these descendants that sends $u$ to the root and preserves and reflects every directed edge with its letter label. The alphabet in `Realizes` is finite. A fixed injection of $q$ letters provides $q$ distinct children of each word.

The manuscript identifies word length with graph distance. A parent path reaches the root in that length, and an edge changes the length by one. Every vertex in positive levels has exactly one parent, so a cycle would give its longest word two parents. Lean works directly with words. The graph distance and countability translations are manuscript arguments.

## Comparison targets

The declarations are in `LevelGrowthChallenge`.

| Manuscript | Declaration | Formal claim |
| --- | --- | --- |
| Lemma 1 | `subCayley` | Removing a suffix gives the labelled descendant embeddings. |
| Theorem 2 | `marker` | Every sequence $b_{n+1}\le q b_n$ of nonnegative integers permits the level recurrence $c_{n+1}=q c_n+b_n$ with $c_0=1$. |
| Corollary 3 | `exactProfile` | The successive excess conditions on a prescribed integral sequence suffice for its realization. |
| Corollary 4 | `linear` | The level sizes $q^n(n+1)$ admit a realization. |
| Lemma 5 | `product` | Pairing words multiplies both level sizes and ordinary alphabet sizes. |
| Theorem 6 | `roundProfile` | For each real profile with nonnegative nonincreasing increments and integer $q\ge2$, the rounding error in level $n$ is between $0$ and $(q^n-1)/(q-1)$. |
| Theorem 7 | `fractional` | For $0<\beta\le1$, the quotient by $q^n n^\beta$ tends to any prescribed $A>0$. |
| Theorem 8 | `growth` | For real $\gamma>1$ and $A>0$ and integer $q\ge2$, a tree with finite alphabet and the specified embeddings and children has $c_n/(q^n n^{\gamma-1})\to A$. |

The excess in Corollary 3 uses natural subtraction with an explicit inequality ensuring nonnegativity. The manuscript translates the excess condition to discrete concavity by dividing by powers of $q$ for $q\ge1$. The library uses Mathlib's concavity theorem for real powers and its limit at infinity. The displayed limits concern $n\to\infty$, so the value of the quotient at zero is immaterial. The logarithmic example and the numerical table illustrate the rounding theorem in the manuscript.

## Verification

[Audit.lean](../lean/scripts/Audit.lean) traces the library and Solution declarations. The [proof routes](paper_routes.tsv) specify the manuscript dependencies. The [replay script](../checks/replay.py) compares Lean exports using Lean, Nanoda and verified Con-Ron. The comparator permits `propext`, `Classical.choice` and `Quot.sound`. The statement placeholders belong to Challenge.

The [finite checks](../checks/trees.py) enumerate every permitted choice of the marked levels for the listed small alphabets and depths, including empty alphabets, empty marker sets and extinction of the marked family. Membership is decided by the position of the first marker. The checks test the level recurrence, left extensions, factor closure and suffix embeddings. They check independent binary tracks and reproduce the square-root table and bounds by integer arithmetic.

## Related work and further questions

A search on 27 December 2026 covered the citation chains of Lawler and Sokal and of [Sokal and Thomas](https://doi.org/10.1007/BF01019776), factorial languages, subperiodic trees, arXiv, GitHub, Palomar and Zenodo metadata. [Gerhold and Skeide](https://arxiv.org/abs/1402.0198v2) give a sufficient test in Theorem 5.7 using rounded roots of consecutive level sizes. Their Example 3.14 gives the weakly increasing words that yield an elementary linear factor on two letters. [Greenfeld](https://arxiv.org/abs/1706.09845v1) uses growth types allowing a change of scale in the length variable. The rounded-root test fails for the stated growth, and rescaling the length loses the polynomial exponent.

The construction uses integer exponential bases. A possible extension would replace the unrestricted ordinary alphabet by a family with a nonintegral growth rate. One would need to control the number of admissible extensions of the marked words at each length while preserving factor closure.
