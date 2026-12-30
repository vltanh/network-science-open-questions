# Perfect one-factorizations of random regular graphs

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Finite checks](checks/perfect.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/PerfectMark/comparator.json) · [Credits](CREDITS.md)

[Wormald's question](../../../questions/wormald1999.12.json) compares the uniform graph law with the law weighted by the number of perfect one-factorizations. In such a decomposition every pair of matchings forms a Hamilton cycle.

The draft proposes mutual contiguity for even order and every fixed degree $d\ge3$. In particular, the uniform simple regular graph would have a perfect one-factorization with probability tending to one. Theorem A gives the sharp simultaneous probability for any fixed set of pairs among independent uniform matchings. Theorem C computes the correction when two decompositions share edges. It uses cyclic markings, projection onto short-cycle polynomials, and exposure of paths common to several Hamilton conditions.

The graph argument uses [Vine, Lemma 4.4](https://doi.org/10.5281/zenodo.25650699) for ordinary one-factorizations and [Wormald, Theorem 4.1](https://doi.org/10.1017/CBO9780511721335.010) for small subgraph conditioning. [Zixuan He's preprint](https://worldresearchstate.com/research/papers/WRS-P009447/v/1/) states the same contiguity and existence conclusions in Theorem 3. Its Theorem 1 gives a sharp extension estimate for arbitrary fixed families of prescribed disjoint perfect matchings, and its Corollary 2 treats independent matchings. The proof in this draft is independent and treats a fixed graph of constraints on random matchings with bounded edge prescriptions. Expert review of the draft remains open.

## Reproduction

~~~sh
python3 -B checks/perfect.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The Python standard library checks compare exact cycle moments with enumeration. They test the marked word rule against all matching completions of small sets of holes, compare graph counts with the local permutation calculation, and check the exceptional splices of path links. Floating point is confined to the exponential mass and series tests.

The [formal comparison](docs/alignment.md) covers finite inequalities, the scalar flow and the infinite second moment series. The main probabilistic arguments remain manuscript proofs. To verify the [archive](submission.zip), extract it into an empty directory, run `lake build` there and run `python3 -B checks/replay.py /path/to/extracted/project` here. Replay uses Lean, Nanoda and verified Con-Ron.
