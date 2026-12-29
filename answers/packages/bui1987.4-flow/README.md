# Network flow for graph bisection at growing degree

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/FlowBisection/comparator.json) · [Credits](CREDITS.md)

The [growing-degree question](../../../questions/bui1987.4.json) concerns [Bui, Chaudhuri, Leighton and Sipser](https://doi.org/10.1007/BF02579448), particularly Algorithm 2 on pp. 183–184. At positive width $b>d(d+1)$ and diameter at most four no radius can give both a feasible vote and the required verification flow. For half-size $m^{10}$, degree $m^4$ and width $m^9$ with $m$ even, the draft proves this obstruction with high probability under uniform labelled multigraphs and under uniform port pairings, each conditioned on width. It applies to the full balls in both phases, even if infeasible votes are omitted.

A separate polynomial algorithm uses finite terminal capacities from a lazy walk, strict cut improvement, internal transport and an eigenvalue test. It certifies the unique optimum with high probability in the pairing model for every growing degree in the proposed width range. Its success at all degrees under uniform weighting of multigraphs remains open.

The Lean comparison covers the deterministic statements in [the correspondence](docs/alignment.md). The probabilistic results and the recovery and verification arguments are manuscript proofs.

## Verification

Run from this package with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/flow.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The finite checks enumerate port pairings, verify their weights and projection inequalities, and test ball overlap and the width obstruction on the Hamming graph $H(4,4)$. For $H(4,q)$ the Laplacian is a sum of complete-graph Laplacians acting on separate factors. Tensor products of eigenvectors give gap $q$. A balanced indicator has centered squared norm $q^4/4$, so its cut has size at least $q^5/4$. For even $q$ splitting one coordinate attains this bound. Degree is $4(q-1)$. Thus $q=4$ gives width $256>156$, while $q=2$ lies below the obstruction threshold.

The transport test uses copies of $K_{520}$ with one edge removed per copy and the exposed endpoints matched across. Removing an edge reduces the gap by at most two by the norm of its Laplacian. The internal boundary depends only on set size and the count of included endpoints. The script checks (6) over these possibilities and tests the numerical screening boundary at half-size 513. These examples test finite consequences of the argument.

To replay [submission.zip](submission.zip), extract it into an empty directory, run `lake build` there and use `python3 -B checks/replay.py /path/to/extracted/project` here. The checks use Lean, Nanoda and verified Con-Ron.
