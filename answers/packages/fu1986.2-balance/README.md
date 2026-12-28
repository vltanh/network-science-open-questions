# Balance in the replica trace for dense graph bisection

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/ReplicaBalance/Challenge.lean) · [Comparator](lean/palomar/ReplicaBalance/comparator.json)

For the [Fu and Anderson question](../../../questions/fu1986.2.json), the leading log trace per replica per site is unchanged at every real interaction matrix. Independent fair signs give the smallest possible balanced fraction among centrally symmetric column laws. This gives an error at most $\log(N+1)/N$ at even size $N$.

A separate spin transport argument compares quenched pressures at every temperature. The graph interaction is centered before dropping the constraint. Its removed mean is constant on bisections. The finite trace and gauge inequalities have Lean proofs. The random-disorder comparison and thermodynamic consequences are manuscript arguments.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts use Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/verify.py) use exact arithmetic for column sums, the balancing channel, quadratic attenuation and the mean shift. Stable numerical log sums test the gauge bounds, fractional moments and a common overlap tilt. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

Extract the [archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
