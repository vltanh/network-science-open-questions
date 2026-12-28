# Formal scope

The [manuscript](paper.pdf) constructs nonbipartite Ramanujan quotients. The [Challenge](../lean/palomar/RamanujanQuotients/Challenge.lean) specifies the formal statements. The [proof routes](paper_routes.tsv) give their dependencies.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `pair` | Identify the original vertices with representative and side pairs. |
| Lemma 2 | `edge` | Read each labelled step on the double cover. |
| Theorem 3 | `simple` | Show that the quotient has distinct neighbors, no loops and reverse labels. |
| Lemma 4 | `endpoint` | Read a word on the quotient by projection of its group product. |
| Theorem 5 | `connected` | Deduce connectivity and nonbipartiteness from reachability. |
| Lemma 6 | `sheet` | Relate the orders and sum a lifted function on either side. |
| Theorem 7 | `transfer` | Pass relative spectral bounds to centered quotient modes. |
| Theorem 8 | `closure` | Detect closure of a side-changing word by a group equation. |
| Theorem 9 | `fixedCount` | Count fixed points of a closing word by the centralizer. |
| Lemma 10 | `traceZero` | Detect a scalar square of a nonscalar matrix in dimension two. |
| Lemma 11 | `candidate` | Choose a candidate norm with favorable residues. |
| Lemma 12 | `admissible` | Avoid the forbidden residues in the three-square theorem. |
| Theorem 13 | `witness` | Produce a primitive quaternion norm using the three-square theorem. |

## Interpretation

A labelled Cayley graph comes with a binary coloring, a left involution and right generator steps that exchange the colors. The generic statements use the zero side as representatives. They identify the double cover, prove simplicity under distinct inverse-closed generators with no collapsed edges, and deduce connectedness and nonbipartiteness from reachability upstairs.

The spectral statement transfers an absolute bound on real adjacency eigenfunctions summing to zero on each side. It applies to the unnormalized labelled adjacency sum. Closure counts use words changing sides, and the fixed-point formula requires a solution of the conjugacy equation. The witness statement assumes Legendre’s three-square theorem explicitly.

## Manuscript scope

The LPS spectral theorem, quaternion factorization and girth bound are external inputs. Specialization to the projective group, centralizer size, cycle enumeration, typical return length bound and orbit count are manuscript arguments. Lean does not prove the full infinite-family assertion.

The [checks](../checks/quotients.py) enumerate the projective representatives, build labelled quotient adjacencies and compare shortest cycles with arithmetic counts. The integer moment certificate tests strict spectral bounds on the examples with $q=13,17$.
