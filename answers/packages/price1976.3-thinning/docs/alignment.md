# Formal statements and scope

[Manuscript](paper.pdf) · [Definitions](../lean/PriceSample/Defs.lean) · [Challenge](../lean/palomar/PriceSample/Challenge.lean) · [Solution](../lean/palomar/PriceSample/Solution.lean)

## Sampling convention

[Price, pp. 294–296 and 301](https://doi.org/10.1002/asi.4630270505) takes one plus the citation count as the number of successes and writes the density with second beta argument $c=m+2$. His question concerns shifting that argument by a common amount. The [publisher abstract of Brookes](https://api.crossref.org/works/10.1108/eb026591) describes a distribution-free binomial sampling theorem for finite discrete distributions. [Arratia, Liggett and Williamson, Section 2](https://doi.org/10.1214/ECP.v19-2923) give the binomial transform, conditioning and successive Yule–Simon ratios explicitly. The manuscript tests this exact sampling rule under both choices of the count being thinned.

Index $i$ in Lean denotes the cell at score $i+1$. The predicate `Profile c x` requires positivity and the ratio $(i+1)/(i+1+c)$ for the step from $i$ to $i+1$. Integration by parts identifies this profile with $B(i+1,c)$ up to scale. The recurrence determines every entry from the first. A finite input is `cut M x`, retaining precisely the entries with $i<M$. Any positive finite profile satisfying the recurrence through the last step extends by that recurrence.

At $d=0$ a paper is kept and its citations are thinned. At $d=1$ all successes are thinned and only positive counts enter the output. `sample d p x j` is the expected frequency of cell $j+1$, with no renormalization. The series `raw` omits the factor $p^{j+d}$. The corresponding `fit` is $D_{j+1}$. The existence of one parameter shift is a question of constancy of these ratios after inversion. A common factor in the sampled frequencies cancels. The comparison allows the fitted parameter to depend on the source law, cutoff, sampling probability and counting convention.

## Correspondence

The names are in `PriceSample`, with comparison statements in `PriceSampleChallenge`. The [proof dependencies](paper_routes.tsv) use the manuscript labels.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `residual` | The Taylor coefficient discrepancy is a convergent sum for every bounded nonnegative input. |
| Theorem 2 | `whole` | On infinite support the fitted value exceeds $c$, decreases strictly and satisfies the stated upper bound. |
| Corollary 3 | `limitFit` | The successive fits converge to the underlying second beta argument. |
| Theorem 4 | `finiteAbove` | At a finite cutoff every local fit exceeds $c$. |
| Theorem 5 | `turn` | If a step between successive finite fits is nondecreasing, the next one is strictly increasing when defined. |
| Theorem 6 | `terminal` | The last ratios satisfy the inversion equations and the strict bound selecting the increasing branch. |
| Theorem 7 | `identify` | At a given cutoff and counting convention the terminal ratios uniquely determine the retention rate and the second beta argument. |
| Corollary 8 | `finiteGap` | For any positive shape, nontrivial thinning makes the last fitted value exceed its predecessor. |
| Corollary 9 | `noShift` | There is no constant fit on infinite support or at any finite cutoff of at least three. |
| Lemma 10 | `levelProfile` | Successive differences preserve positivity and increase the second beta argument by one per step. |
| Theorem 11 | `productIdentity` | The Cauchy products of the formal series from direct sampling and parameter mixing agree coefficient by coefficient. |
| Theorem 12 | `shifts` | The infinite sample is a positive sum over integer shifts with one common normalization factor. |
| Lemma 13 | `marked` | Weighting a binomial cell by its count gives the binomial rule with a retained marked item. |

## Reading the hypotheses

In Lemma 1, `errorTerm d p b x k` is $h_{k+2}$ at candidate $L=b$. Multiplying the formal identity by $p^{j+1+d}$ gives the manuscript's coefficient at index $j+1$. The Lean proof sums the coefficient identity directly. The finite sign argument puts all terms beyond the first omitted cell equal to zero.

The hypotheses $d<c$ or $d\le c$ are explicit in the shape tests. In particular $d=0,1$ are both allowed when $c>1$. Theorems 6 and 7 and Corollary 8 use $c>0$ without a restriction comparing $c$ and $d$. There $M=j+3$ for $j$ starting at zero. Theorem 7 compares exact fitted ratios from profiles with possibly different scales. The theorem applies at full observation as well.

The operator `level x k` takes successive differences. It corresponds to $x^{(k)}$ in the manuscript. The Cauchy products in Theorem 11 are sequences indexed by coefficient degree. Theorem 12 evaluates the series at $1-p$ by absolute convergence. It states the identity multiplied by $N$, proves positivity of $N$ and of the individual weights, and uses the parameter increment from Lemma 10. The probability interpretation uses the additional identity $N=p^{1-c}$.

## Limits

The beta integral, probability normalization, binomial interpretation, arbitrary real publication credit, examples, exceptional cutoffs and identification from consecutive cells on infinite support are manuscript arguments. The closed forms of the normalized weights and the consequences for marked samples and mean matching are in the manuscript. The comparison concerns exact expected frequencies under independent item retention. There is no inference about the fit of a random empirical table or the effect of a journal selection rule.
