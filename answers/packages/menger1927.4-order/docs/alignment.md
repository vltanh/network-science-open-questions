# Formal statements and scope

[Manuscript](paper.pdf) · [Definitions](../lean/PortCurve/Defs.lean) · [Challenge](../lean/palomar/PortCurve/Challenge.lean) · [Solution](../lean/palomar/PortCurve/Solution.lean)

## Interpretation

[Menger, p. 107](https://doi.org/10.4064/fm-10-1-96-115) asks about a curve of order $n$ universal for curves of order $n$, at least for some $n$. The main theorem takes $n=3$ and allows all curves of order at most three as sources. [Kurventheorie, p. 369](https://archive.org/details/owb_P6-CDQ-976) considers the least order $f(n)$ of a host for that broader class.

`Bound p b` counts frontier points, regardless of which components contain them. Every neighborhood of the point must contain a neighborhood with this bound. Taking interiors gives the same property for open neighborhoods. In `Admits X b`, one set $P$ is chosen before the point and neighborhood. Every resulting frontier is contained in $P$, and for points of $P$ the bound two holds on the same neighborhoods. This is property $P_b$ of the manuscript. The order reduction uses neither compactness nor connectedness. In particular a decreasing sequence of closed supports can have empty intersection.

## Correspondence

The names below are in `PortCurve`, with comparison statements in `PortCurveChallenge`. The [proof dependencies](paper_routes.tsv) use the manuscript labels.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `change` | Changing a set only inside a small closed support with at most two frontier points leaves at most one local frontier point in its interior. |
| Lemma 2 | `move` | A local frontier consisting at most of the specified point can be replaced by at most one point of order at most two. |
| Lemma 3 | `tidy` | With a closed set protected, the cardinal bound on a finite frontier survives moving all frontier points to points of order at most two. |
| Theorem 4 | `ordinary` | Every metric space of order at most three admits the common set required in property $P_3$. |
| Lemma 5 | `reaches` | Sufficiently small neighborhoods of a missing limit point have frontiers meeting the approaching set of finite frontier. |
| Lemma 6 | `directions` | Disjoint sets of finite frontier approaching a common excluded point from three directions preclude order at most two there. |
| Lemma 7 | `collar` | At a port there is a small closed connected collar and a closed connected remainder meeting only at a replacement port, with the specified frontiers. |
| Lemma 8 | `posimodular` | The sum of cut widths cannot increase under mutual subtraction. |
| Lemma 9 | `trim` | A finite family of sets of bounded cut width can shrink to disjoint subsets with the same union and bound. |
| Lemma 10 | `pairing` | Contact at all levels is an equivalence relation with classes of size at most two. |
| Theorem 11 | `host` | A diagram on compact Hausdorff threads with the exit bounds gives a compact connected metrizable quotient satisfying $P_b$. |
| Theorem 12 | `embed` | A drawing gives an embedding in any Hausdorff target with a continuous map from threads identifying precisely those related. |
| Lemma 13 | `shrink_mesh` | If the intersection along each thread has at most one point then the nested closed pieces shrink uniformly around each source point. |
| Lemma 14 | `inherited` | Property $P_b$ passes to embedded subspaces. |

## Hypotheses and limits

Lemmas 5 through 7 use connected metric spaces. The collar lemma assumes the piece is regular closed and connected with finite frontier. The small frontiers at the specified port must have size at most two and lie in the given set $P$. The equality of frontiers in the conclusion records which ports survive. Regular closedness of the resulting pieces is justified in the manuscript. In the cut lemmas, edge labels are distinct even when endpoints coincide. Lemma 9 permits empty pieces.

`Diagram` assumes refining clopen partitions forming a neighborhood basis, connected reflexive symmetric adjacency on each partition, projection to the preceding level, the condition on neighboring parents and realization of adjacency by related threads. `Degrees` bounds the number of threads inside a block related to some thread outside. For distinct related threads the union of their blocks must have at most two such exits at arbitrarily late levels. Theorem 11 assumes a nonempty thread space and $b\ge 2$. It constructs a quotient with exactly the prescribed fibers.

Theorem 12 assumes compact threads and a compact Hausdorff source. The closed pieces in `Drawing` can be empty. They are constant on blocks, cover the source at every level, are nested along each thread and satisfy the neighborhood condition of Lemma 13. Meeting pieces imply contact. Conversely, contact of nonempty pieces implies intersection of their parents. This last condition controls unintended contacts between assigned vertices.

The passage from finite cuts to a graph and the refinement principle are manuscript arguments. The construction of the particular diagram, its exit bounds, the dimension argument, the drawings obtained by waiting for finite patterns and the exact lower bound by a star are outside the Lean proofs. The main theorem and construction theorem depend on those arguments. The construction for larger $b$ covers the class defined by $P_b$ and leaves universality for arbitrary curves of order $b\ge4$ undecided.
