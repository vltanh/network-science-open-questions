# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/HighConnectivity/Challenge.lean) · [Solution](../lean/palomar/HighConnectivity/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [definitions](../lean/HighConnectivity/Defs.lean) express a simple graph as a symmetric irreflexive relation restricted to a finite vertex set. The cut size counts edges by their outside endpoint. Connectivity requires the graph to have order greater than the target degree and paths between any surviving pair after the stated vertex deletions. Paths use the reflexive transitive closure of adjacency restricted to the surviving vertices.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `generator` | Bound simultaneous jumps by the incident sums under the vertex sign condition. |
| Lemma 2 | `hitting` | Deduce the incident rate lower bound from the count of eligible pairs. |
| Lemma 3 | `trim` | Bound the cut after removal of a vertex with at most one internal neighbor. |
| Lemma 4 | `internal` | Control saturated vertices by the number of internal jumps given the incidence bounds. |
| Lemma 5 | `contacts` | Identify the exceptional case under the contact and simplicity inequalities. |
| Lemma 6 | `exponent` | Prove decay of the ratio of powers for every fixed admissible size and degree. |
| Lemma 7 | `switchBound` | Convert weighted forward and reverse counts into a bound on layer weights. |
| Lemma 8 | `expansionStep` | Lower bound the supply of internal marked edges on either side. |
| Lemma 9 | `neighborhood` | Deduce the full neighborhood inequality from expansion and the bounded-size test. |
| Theorem 10 | `vertexConnectivity` | Prove vertex connectivity, by paths in the graph after arbitrary admissible deletions. |

Theorem 10 takes the expansion and neighborhood estimates as deterministic hypotheses. The process law, population estimate, density calculation, integration, incidence inputs, probabilistic switching argument, derivation of these hypotheses with high probability and final asymptotics are manuscript proofs. The formal statements do not define the distribution of the process or verify the cited saturation theorem.

The [finite checks](../checks/connectivity.py) enumerate small regular graphs, test pruning and incidence inequalities, and compare direct vertex deletion with the existence of a small separating neighborhood. An explicit cubic example tests the extension of a separated pair to a triple.
