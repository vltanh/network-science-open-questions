# Exact stopping with local queries and the cost of a hidden partition

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/LocalStop/comparator.json) · [Credits](CREDITS.md)

[Lovász's question](../../../questions/lovasz1996.5.json) concerns exact stationarity of the current state of a walk on an exponentially large graph. The question appears on page 33 of the [Yale report](https://www.cs.yale.edu/publications/techreports/tr1029.pdf). The [survey typescript](https://www.cs.cmu.edu/~15859n/RelatedWork/random-walks-on-graphs.pdf) discusses approximate mixing on page 42.

Given an upper bound $H$ on the worst optimal mean and a parameter $B$ bounding the number of states, reduced transition denominators and reciprocal stationary masses, the draft gives an exact stop in $O(H\log B)$ expected steps. Its expected work is polynomial in $H$ and $\log B$ under the enumeration and transition sampling assumptions of Section 1. A rare correction uses the rejection idea of [Göbel, Liu, Manurangsi and Pappik](https://arxiv.org/abs/2410.00882). Independent transitions from specified states suffice for the correction even without probability queries.

The logarithmic loss can be necessary on regular graphs with hidden partitions, even with entry queries and stationary samples. A small computable orbit chain instead permits the exact optimum. The oracle lower bound leaves open the effect of explicit descriptions of particular sampling graphs. Continuous ball walks are outside the finite model.

Lean checks finite and scalar steps of the analysis. The implementation, graph construction, exploration coupling, probabilistic estimates and quotient argument are manuscript proofs. Independent automated review considered the argument. Expert review is open.

## Reproduction

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/stopping.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The arithmetic checks use periodic, singleton and nonuniform examples, invert rounded binomial observation channels, count signed path histories, and verify a minorization on a fixed small graph with the matching construction.

For a fresh replay, extract [the archive](submission.zip) into an empty directory and run `lake build` in it. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
