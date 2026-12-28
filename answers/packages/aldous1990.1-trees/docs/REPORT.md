# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/BipartiteWalk) · [Challenge](../lean/palomar/BipartiteWalk/Challenge.lean) · [Solution](../lean/palomar/BipartiteWalk/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Model

The [definitions](../lean/BipartiteWalk/Defs.lean) use a finite linearly ordered label type and a Boolean side map. Opposite labels are adjacent. The order breaks leaf ties. A forest on covered set $S$ is a parent map fixing $S$, alternating sides outside $S$ and reaching $S$ from every label. For a singleton $S$ this is exactly a tree directed to that root. A path to the root gives connectivity, and every other label has one outgoing edge with no directed cycle possible outside $S$.

`Gate` identifies the last vertex before entry into the covered set. At a covered vertex the gate is that vertex itself. `owner` gives its parent, the first covered ancestor. The marks are stored in the side order of the current vertex. `tip` selects the second mark when its owner is on the first side. Otherwise it selects the first. `Ready` tests that the first owner is on the first side and that the selected mark is unseen.

`Mode.direct`, `Mode.via` and `Mode.same` are (a), (b) and (c) of the walk. A spare for (a) is a pair, and a spare for (b) or (c) has the current vertex as fixed second coordinate. In (b) the parent can coincide with the most recent discovery. The branch distinguishes this outcome from (a). An empty spare set gives zero multiplicity.

## Results

The comparison uses `BipartiteWalkChallenge`. The [audit](../lean/scripts/Audit.lean) checks the library and Solution. The following declarations are in `BipartiteWalk`.

| Manuscript | Declaration | Argument |
| --- | --- | --- |
| Lemma 1 | `firstStep` | Solve the alternating first-step equations over the rationals |
| Lemma 2 | `endpoints` | Characterize the marks at a singleton and at coverage |
| Theorem 3 | `transport` | Merge a newly exposed block, reverse the mark update and recover the original draw |
| Corollary 4 | `multiplicity` | Restrict the bijection to a prescribed output triple and continuation |
| Lemma 5 | `mass` | Sum available symbols over allowed labels within a branch |
| Theorem 6 | `completion` | Induct on the number of unseen vertices using the output count |
| Corollary 7 | `exactKernel` | Count tickets producing a given triple and prove positivity of the denominator |
| Theorem 8 | `enumeration` | Recover the least leaf and its parent, then compare counts for surjectivity |
| Theorem 9 | `transcript` | Restore a parent and pass an arbitrary initial weight to the remaining list of discoveries |

The first word in `words` retains the fixed terminal root letter. For the Python decoder this letter is implicit. `flow` sums the weights of all tickets that lead to a given final state through a prescribed list of labelled discoveries. Taking an indicator of an initial parent map selects exactly one tree. The spare product `slots` gives the multiplicity and `rebuild` recovers that map.

The statements are about finite counts and rational identities. The manuscript explains their interpretation as conditional probabilities, the rank relabelling convention and the derivation of the first-step equations from a simple random walk. No probability space for infinite paths enters the comparison. The printed (c) on page 454 fails to normalize. The simple walk specifies the intended process.

## Direct checks

[trees.py](../checks/trees.py) enumerates functions, rejecting cycles outside the roots. For each covered set and current vertex it checks all marks and draw pairs against an independent enumeration of continuations and spare symbols. It solves the killed walk's visit equations by rational elimination. The expected visits to a covered parent divided by its degree give its exit probability along a specified new edge. Subtract the initial visit when counting (b) from the current label.

These checks use $1\le m,n\le3$, the star $K_{1,6}$, $K_{2,4}$ and $K_{3,4}$. The word tests include $K_{4,4}$. For $1\le m\le2$ and $1\le n\le3$, every initial root, marking and sequence of draws is tested against the probabilities of full labelled transcripts. The program checks the worked $K_{2,2}$ probabilities separately, and samples a tree history on $K_{9,12}$ with a fixed seed.

## Prior work

[Aldous (1990)](https://doi.org/10.1137/0403039) poses the question on page 451 and gives Algorithm 4 on pages 453 and 454. [Knuth (1968)](https://doi.org/10.4153/CJM-1968-104-8) treats restrictions on the parent colors in a tree code. [Moon, Sections 2.3 and 2.4](https://www.math.ucla.edu/~pak/hidden/papers/Moon-counting_labelled_trees.pdf#page=9) presents leaf deletion by class and applies it to bipartite trees. The word enumeration is classical.

[Hu, Lyons and Tang (2021)](https://doi.org/10.1214/20-AIHP1101) relate first entrances and last exits. [Fredes and Marckert (2023)](https://doi.org/10.1002/rsa.21101) give a combinatorial proof of the tree law by decomposing covering paths. [Zheng, Theorem 6.2](https://arxiv.org/abs/2610.13063v2) gives the law of discovery orders conditional on a tree. The [associated Lean development](https://github.com/YuZh98/aldous-broder-lean) concerns the order-mass identity, tree law and stopped forests. The argument here acts on individual discoveries, including branch choices, with an explicit inverse and one fresh pair of letters per discovery.

Searches on 28 December 2026 covered these citation chains, arXiv, GitHub, Lean community discussions, Palomar, Zenodo and DataCite. No prior account of this marked update or its transcript bijection was located.
