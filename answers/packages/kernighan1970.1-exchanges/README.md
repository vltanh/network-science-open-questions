# Beyond pairwise optimality in balanced graph partitioning

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/REPORT.md) · [Challenge](lean/palomar/BalancedExchange/Challenge.lean) · [Comparator](lean/palomar/BalancedExchange/comparator.json)

[Kernighan and Lin](../../../questions/kernighan1970.1.json) ask how to find a simultaneous interchange once no repartition of two blocks improves the cut. The [bin search](../../literature--kernighan1970.1--bin-search.json) treats interchangeable vertices. This draft relates the size of a necessary move to the structure of the cost matrix.

Let $k$ blocks have $n$ vertices each. A four-point matrix is symmetric and the maximum of the sums of the two costs in each pairing of four distinct vertices occurs at least twice. A deletion removes a vertex from this test. It stays in the partition, with unrestricted incident costs. The cut sums both orientations of each external edge.

* [Four-point costs](docs/paper.pdf#page=6) make single swaps sufficient. Sum the best nonnegative swap gains over unordered block pairs and multiply by $\lfloor n/2\rfloor$ to bound the optimality gap. The coefficient is sharp.
* [One deletion](docs/paper.pdf#page=10) permits a quadratic search for an improving move or a proof of optimality. A suboptimal pairwise optimum admits improvement in at most $n+1$ edits touching at most $\min(k,n+1)$ blocks. [Both bounds](docs/paper.pdf#page=12) are attained together.
* [Several deletions](docs/paper.pdf#page=17) give proximity to an optimum when no swap improves between blocks free of exceptions. For $k\ge3$, $n\ge2$ and deletion budget $d\ge2$, the worst distance from a suboptimal pairwise optimum to an improvement is of order $\min(kn,dn^2)$ in edits and $\min(k,dn^2)$ in touched blocks. The [lower examples](docs/paper.pdf#page=21) have metric costs with an ultrametric ordinary part. They allow arbitrary relabeling.

## Run a search

Use Python 3.11 or later in this directory. The example constructs the prescribed one-exception instance, finds a short improvement and verifies the global optimum using prices.

~~~sh
PYTHONPATH=checks python3 -B - <<'PY'
from certificate import check
from examples import stairs
from solve import solve
from trade import improve

w, labels = stairs(4, 3)
short = improve(w, labels)
proof = solve(w, labels, limit=1)
assert len(short["moved"]) == 4
assert short["ordered_cut"] == check(w, labels, proof)
print(short)
PY
~~~

For the command line, `instance.json` contains `weights`, a square symmetric integer matrix, and `labels`, a balanced vector of consecutive integers starting at zero. The diagonal is ignored. Scale rational costs to integers with a common denominator.

~~~sh
python3 -B checks/solve.py --short <instance.json
python3 -B checks/solve.py --stable --limit 4 <instance.json >proof.json
python3 -B checks/certificate.py instance.json <proof.json
~~~

`--short` requires at most one deletion. It returns a move, with zero gain indicating global optimality. The full search returns an optimum and a [price certificate](docs/paper.pdf#page=15) for each admissible grouping of a minimum deletion set. The number of groupings can grow as a Bell number. `--limit` bounds the deletion search. Failure at that limit gives no conclusion about the cut.

The default search minimizes the deletions required for the four-point condition. `--stable` minimizes them subject to swap stability between the remaining exception-free blocks as well. For this choice the returned optimum is within $dn^2$ edits. The default has that guarantee if the selected deletion set satisfies stability, in particular at a pairwise optimum. The [verifier](checks/certificate.py) checks optimality independently of how the exceptions were selected. It does not test their minimality.

## Verification

Use the [pinned toolchain](lean/lean-toolchain) and [dependency revisions](lean/lake-manifest.json).

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py --exhaustive
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Finite checks](checks/verify.py) include direct cut enumeration and tests of malformed certificates. The [archive](submission.zip) contains the Lean project. The [replay script](checks/replay.py) audits the library and compares fresh exports with Lean, Nanoda and verified Con-Ron. See the [credits](CREDITS.md) for sources and roles.
