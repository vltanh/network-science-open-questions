# Cycle likelihoods and contiguity for the random star 2-process

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/StarPaths/comparator.json) · [Credits](CREDITS.md)

For degree two, the draft answers [Wormald's Conjecture 6.4](../../../questions/wormald1999.22.json) affirmatively. Conditional on completion, the star process and the uniform simple regular model are mutually contiguous. Under the uniform model their likelihood ratio tends in law to a positive Poisson product of expectation one. Degree one is immediate from symmetry. [Zixuan He, Theorem 2](https://worldresearchstate.com/research/papers/WRS-P009400/v/1/paper.pdf#page=2) claims degree-two contiguity via a different argument and asymptotic singularity for every sufficiently large fixed degree. The independence number separates the graph laws in that range. The precise degree threshold remains open.

During the first phase active components are paths of odd order. A uniform pairing joins their ends in the last phase. The likelihood contribution of an ordered cycle list can be expressed as a weighted probability of hitting the cumulative cycle lengths in a random permutation of the paths. A renewal estimate controls the long intervals. Four-cycles occur only before the last matching.

[Lean](docs/alignment.md) verifies the deterministic inequalities and identities listed there and a general theorem transferring contiguity from bounded overlap. The process limit, renewal estimate, cycle enumeration and application to graph laws are manuscript proofs.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/paths.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract the [archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [finite checks](checks/paths.py) compare the weighted boundary formula with direct recursive pairing in exact rational arithmetic. The script also integrates the path and closure equations numerically.
