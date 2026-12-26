# Correspondence with the degree enumeration proof

[Manuscript](paper.pdf) · [Statements](../lean/palomar/IsomerDelay/Challenge.lean) · [Proof imports](../lean/palomar/IsomerDelay/Solution.lean)

## Interpretation

A graph is a natural-valued array on a finite vertex type. `Valid` means symmetric with zero diagonal. Addition and truncated subtraction are entrywise. `mass` counts every copy twice. A Boolean assignment closed on edges is constant on each connected component, so `cuts` has cardinality $2^c$ for $c$ components. This translates the component budget into a power-of-two bound. The test on nonconstant closed assignments means that each side has a vertex of positive residual demand. The fixed matrix in `completion` may include the auxiliary connectivity edges. The existence proof in Lean constructs the free part by induction. The manuscript gives a direct interval pairing.

In `row_test`, $L,H,M$ are the sums of lower bounds, capacities and future masses of compulsory groups. The optional index set is $O$, $t$ is the chosen subset, and $b$ counts groups incapable of joining the row. These are the aggregate parameters after the local feasibility tests in Section 2. The theorem takes the size and ordering of the greedy choice as hypotheses.

For a fixed positive support, restrict the vertex type to it in `binary_diameter`. The length bound is an upper bound. `Packet` permits directed mass six on either side of the scaled edit and twelve in either direction in the correction. In `layer`, $Y$ is a feasible lower graph and $P$ may join every position inactive in $Y$ to the same position active in $Y$. Connectivity of $P+Y$ then tests just the active part. It makes $P+X$ connected for connected upper $X$ as well, since the upper graph includes all lower active positions in its support.

In `Atlas`, use the group of permutations preserving the immutable colours. Allow rearrangements of residual degrees, aligning back to the prescribed positions at lookup. Lower graphs can be taken on all permitted arrangements of the lower list, decorations as signed arrays, upper objects as signed arrays, and the lift as addition. The allowed relation requires a valid reduction. The base map transports to the stored representative, and the mark map selects the least image under the stabilizer. Extending these choices to all decorations is possible by finiteness of the group. The automorphism result gives a generating criterion by containment in an arbitrary subgroup. The relative transports in this criterion are inverses of those displayed in Section 5, hence generate the same subgroup. In `lift_marked`, $D$ is the set of finished positions and $I$ the ordered interface fixed pointwise.

The charging lemmas take the injection and rate hypotheses supplied by the parser and table construction. The release lemma uses cumulative production including released answers. The selection of profiles, implementation of the parser, applications of the abstract results, delay in the bit model, and correspondence of the executable programs are outside the kernel checks.

## Targets

The target names below are in `IsomerDelayChallenge`. Their proof counterparts are in `IsomerDelay`.

| Section | Declaration | Content |
| --- | --- | --- |
| 2 | [`completion`](../lean/IsomerDelay/Complete.lean) | A completion with a fixed edge floor exists exactly under the degree, cut budget and incidence conditions. |
| 2 | [`box`](../lean/IsomerDelay/Alloc.lean) | Integral boxes realize every intermediate total. |
| 2 | [`row_test`](../lean/IsomerDelay/Greedy.lean) | Sorting optional groups by capacity and mass gives an exact interval test. |
| 3 | [`merge`](../lean/IsomerDelay/Join.lean) | An edit of free copies can halve the number of closed cuts. |
| 3 | [`repair`](../lean/IsomerDelay/Join.lean) | A bound on cut growth controls repair cost. |
| 3 | [`decrease`](../lean/IsomerDelay/Reduce.lean) | The prescribed pair of degree decreases uses a bounded edit. |
| 3 | [`advance`](../lean/IsomerDelay/Progress.lean) | A sparse packet move freezes all common copies and promotes a fixed fraction of the gap. |
| 3 | [`binary_diameter`](../lean/IsomerDelay/Walk.lean) | The packet walk has length polynomial in the vertex count and bit length of the directed deficit. |
| 3 | [`packet_exponent`](../lean/IsomerDelay/Delay.lean) | The packet exponent is bounded by the bit length of the current mass. |
| 4 | [`layer`](../lean/IsomerDelay/Layer.lean) | From every upper realization there is a bounded edit and unit correction to the lower profile. |
| 5 | [`pair_orbit`](../lean/IsomerDelay/Atlas.lean) | A normalized lower graph and decoration distinguish simultaneous orbits. |
| 5 | [`key_set`](../lean/IsomerDelay/Atlas.lean) | The full key set is invariant under relabelling. |
| 5 | [`recover`](../lean/IsomerDelay/Atlas.lean) | Equal decorated keys supply an explicit isomorphism of lifts. |
| 5 | [`same_parent`](../lean/IsomerDelay/Atlas.lean) | Intersection of nonempty key sets exactly tests equivalence of parents. |
| 5 | [`lifts`](../lean/IsomerDelay/Atlas.lean) | Conjugating a stabilizer element gives a parent symmetry. |
| 5 | [`automorphisms`](../lean/IsomerDelay/Atlas.lean) | Relative transports between ties and one conjugated stabilizer generate every parent symmetry. |
| 5 | [`orbit_loops`](../lean/IsomerDelay/Schreier.lean) | Schreier loops over a marked orbit generate its stabilizer. |
| 6 | [`lift_marked`](../lean/IsomerDelay/Port.lean) | Isomorphisms respecting the interface extend to the attached prefix. |
| 7 | [`table_size`](../lean/IsomerDelay/Delay.lean) | A class and an interface position bound the number of residual rows. |
| 7 | [`prefix_work`](../lean/IsomerDelay/Delay.lean) | Previous row counts and table charges bound prefix work by a linear function of queued answers. |
| 7 | [`fifo`](../lean/IsomerDelay/Delay.lean) | Every scheduled release is available and the final waiting time is bounded. |

[Finite tests](../checks/verify.py) compare labelled solutions with a search over edge entries, permutation classes with group closure, and each intermediate table with its residual degree problem on selected examples. Tests with 4096-bit multiplicities exercise the binary operations. These are finite checks of the implementation.
