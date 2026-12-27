# Paths and distances in infinite realization graphs

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/SwitchPaths/Challenge.lean) · [Comparator](lean/palomar/SwitchPaths/comparator.json)

[Eggleton and Holton](../../../questions/eggleton1979.1.json) study nonisomorphic countable pseudographs with a given degree sequence, joined by switches. Their [1980 abstract](https://doi.org/10.1007/BFb0088904) reports a classification of path components. The abstract does not state the criterion.

The [draft](docs/paper.pdf) derives a test under the path convention that includes rays. Assume infinitely many terms are at least two. A component that is a path with an edge exists exactly when every occurring positive degree occurs infinitely often and some positive degree differs from two. If the conditions fail, every nontrivial component has a vertex with at least three neighbors.

The construction gives more than a ray. Choose a finite nonempty set of occurring positive degrees. Use the multiplicities of the corresponding regular trees as coordinates. In a suitable component, each switch between different realizations changes one or two distinct counts by one in the same direction, and every such change staying nonnegative is possible.

To get the distance between two points, list the required increases. Their cost is the maximum of the largest increase and half the total rounded up. Calculate the cost of the decreases by the same rule and add. For instance going from $(0,2)$ to $(3,0)$ takes five steps, and going from $(0,0)$ to $(3,2)$ takes three.

The [Lean library](lean/SwitchPaths) derives the component and metric from local rules on type multiplicities. The paper checks these hypotheses for pseudographs and proves the obstruction when the degree conditions fail. [The scope table](docs/alignment.md) separates the arguments.

## Reproduction

Use the [Lean toolchain](lean/lean-toolchain), [pinned dependencies](lean/lake-manifest.json) and Python 3.10 or later.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/switching.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [tests](checks/switching.py) compare breadth-first distances on finite boxes, enumerate finite cycle switches and check local pairings of tree branches and path tails. They include loops, parallel pairs and the rooted short-cycle obstruction.

For a clean build extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. The [replay script](checks/replay.py) checks axioms and runs Lean, Nanoda and verified Con-Ron. See [CREDITS.md](CREDITS.md) for sources and review.
