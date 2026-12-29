# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Band/Challenge.lean) · [Solution](../lean/palomar/Band/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `Band`. The bin function has type `Ω → V → ℕ`. Expectations appear as sums after multiplying through by the cardinality of the uniform sample space. The function `cost` prepends each successive point to the list of its predecessors.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `cancellation` | Both bounds for the total variation of a shifted window. |
| Lemma 2 | `saving` | Cubed interpolation inequality for a private coefficient pair. |
| Lemma 3 | `orientation` | Backward choices in one of the orders, for any fixed map without fixed points. |
| Lemma 4 | `packing` | Tuple cost sum given a uniform bound on row sums. |
| Lemma 5 | `sixth` | Sixth moment given the tuple bound in the two orders. |
| Lemma 6 | `chaining` | Simultaneous load bound from expected energies and paths. |
| Lemma 7 | `ordering` | Distinct bounded ranks with the intervening bin estimate. |
| Theorem 8 | `layout` | Existence of an ordering from the link moments, path representations and level sizes. |

The layout uses natural ranks below the vertex count. Injectivity gives a bijection onto this interval by finiteness. The theorem states the span estimate in the direction of nondecreasing bin index. Keys respect strict bin order and the estimate applies in both directions on a tie.

Lemma 9 and Theorem 10 are manuscript arguments. These include net packing, the random function, independence and conditioning for the tuple estimate, construction of the links, and the geometric application. The comparator does not certify the unconditional bandwidth assertion or the literature deduction.
