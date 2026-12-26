# From open paths to sphere probabilities

[The draft](paper.pdf) studies [Broadbent and Hammersley (1957)](https://doi.org/10.1017/S0305004100032680), pp. 631–632 and 635–637. The definitions of outlike and inlike use different data. The former counts self-avoiding walks by the ordered bonds traversed, whereas the latter compares wetting probabilities. The cluster size comparison following Theorem 2 concerns a separate observable.

## Formal model

The [definitions](../lean/HiddenTips/Defs.lean) use integer columns and integer heights in $[-L,L]$. Each undirected bond permits steps in both directions. There are no parallel bonds, so a vertex sequence distinguishes a walk. The relation `Arrives` allows repetitions. The subtype `Walks` requires injectivity of the entire vertex sequence, including the initial base. Its members have a prescribed number of steps.

The relation $U$ specifying permitted steps can be arbitrary. For bond percolation assign independent Bernoulli states to all potential undirected bonds, including unused tip bonds, and use the same state in both directions. These extra coordinates have no effect on the marginal law. Translating every coordinate preserves the law. Reversing a path in this model preserves its openness.

| Draft | Lean proof and scope |
| --- | --- |
| Lemma 1 | [Distance](../lean/HiddenTips/Distance.lean) proves a lower bound on every walk and attains the radius with all bonds open. [Radius](../lean/HiddenTips/Radius.lean) proves equivalence of the events for every pattern of permitted steps, with arbitrary tip sets. The auxiliary invariant remembers an accessible tip whenever the vertex itself may have lost access. |
| Theorem 2 | [Paths](../lean/HiddenTips/Paths.lean) proves finiteness and classifies every walk that crosses between the tips at its earliest possible step. [Translation](../lean/HiddenTips/Translation.lean) compares roots of a single graph and translates the permitted steps. For any pair of bases with different tip status, it proves equality of counts through length $L$ and an excess of two at length $L+1$. |
| Theorem 3 | [Girth](../lean/HiddenTips/Girth.lean) constructs a bijection between paths and successful sets of the same size when every simple cycle has length at least $2n$. A successful set can contain repeated traversals on its witnessing walk. Removing loops from that walk already uses all available edges. |
| Theorem 4 | [Digit](../lean/HiddenTips/Digit.lean) proves the congruence and bounded recovery for coefficient arrays. Here $m=M-n$ and the factor $a^n$ has been removed. The manuscript identifies the coefficient with a geodesic count. |
| Theorem 5 | [Fixed](../lean/HiddenTips/Fixed.lean) proves the equality of the ray and spine failure recursions at $p=1/2$ and the difference in second layer sizes. The assignment of decoration types can be arbitrary. |

The [Solution](../lean/palomar/HiddenTips/Solution.lean) lists the comparison targets. The verification of the crystal postulates, the passage to probabilities, the general formula for walk counts, the cluster size calculation, the girth of the periodic example, the derivation of the tree recursion and the argument for spherically symmetric trees are in the manuscript.

## Finite checks

[arms.py](../checks/arms.py) builds the bonds, measures graph distances by breadth-first search and enumerates simple walks. For small balls it enumerates all assignments of the bonds relevant to first contact. It compares the hit indicators under the same assignment, the leading coefficient and the events of exactly $L+1$ wet atoms. It computes the radius laws of the tree example at $p=1/2$ by counting configurations. All calculations use integers or exact fractions.

## Literature

The reverse implication on p. 637 is distinct from Example 12, which addresses outlike atoms in the original orientation. [Brecht and Colbourn (1988), pp. 187–188](https://cs.uwaterloo.ca/~brecht/papers/discrete-applied-math-1988.pdf#page=3) give the leading reliability coefficient. Wiring the sphere preserves first contact and the individual choices of last bond. This gives the [geodesic comparison](../../../literature--broadbent1957.1--shortest-paths.json).
