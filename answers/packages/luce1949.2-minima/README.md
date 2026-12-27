# Prescribed walk counts and the cost of missing ties

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/WalkMinima/Challenge.lean) · [Comparator](lean/palomar/WalkMinima/comparator.json)

[Luce and Perry](../../../questions/luce1949.2.json) ask for lower bounds on exact-length walks. Every candidate is a subgraph of the complete graph. Comparing the demands to [Barry’s complete-graph counts](https://cs.uwaterloo.ca/journals/JIS/VOL10/Barry3/barry501.pdf#page=19) decides feasibility, even for multiple lengths and prescribed returns.

This draft studies the cost of omitting ties. Require exactly $m$ missing edges on $N$ labeled vertices, with $1\le m\le N/2$. Fix odd $n\ge3$ and let $g=2^{n-1}$. Use integer demands on ordered pairs of distinct vertices. Their spread is the largest demand minus the smallest. The structural tests hold for $N\ge 3n^2+5$, and for $N\ge10$ at length three.

Let $F$ be the number of walks across a missing pair when the omitted edges form a matching. Compute it by the [recurrence](docs/paper.pdf#page=3). For length three it is $N^2-5N-2m+8$. A pair is allowed if both demands on it are at most $F$.

| Condition | Test |
| --- | --- |
| All demands in $[F-g,F+g]$ | Every realization deletes an allowed matching and every such matching of size $m$ works. |
| Spread at most $g$ | Feasibility is equivalent to an allowed matching of size $m$. |
| Spread at most $g+1$ | The matching must also have demands at most $F+g$ between all its distinct endpoints. |

At $N=10$, $m=2$ and $n=3$, the counts are 54 on a missing pair and 58 between separate missing pairs. Threshold 59 can forbid matching both vertices even when they belong to different pairs. Assign that threshold to the edges of a conflict graph and 54 elsewhere. The possible sets of matched vertices are exactly its independent sets of size four.

The decision problem is polynomial at spread at most $g$ and NP-complete at spread at most $g+1$, where it is W[1]-complete with parameter $m$. Counting realizations is #P-complete under polynomial-time Turing reductions even at spread one. The [formal project](lean/WalkMinima) proves the numbered mathematical results. The complexity arguments appear in the [manuscript](docs/paper.pdf#page=7).

## Reproduction

Use the [Lean toolchain](lean/lean-toolchain) and [dependency manifest](lean/lake-manifest.json). The Python scripts use the standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/walks.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [tests](checks/walks.py) compare direct powers with the recurrence and the bounds. They cover incident omissions, the small-order counterexamples, directed demands, independent sets and permanents. The [replay script](checks/replay.py) audits the library and Solution, exports both sides of the comparison and runs Lean, Nanoda and verified Con-Ron.

For a clean build extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. The [alignment notes](docs/alignment.md) describe the quantifiers and [CREDITS.md](CREDITS.md) records the sources and review.
