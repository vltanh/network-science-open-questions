# Credits

The-Anh Vu-Le is the author. [Benjamini, Lyons, Peres and Schramm](https://doi.org/10.1007/s000390050080) asked whether the finite-set bound is sharp and proved the inequality by mass transport. [Aldous and Lyons](https://arxiv.org/abs/math/0603062) studied the invariant isoperimetric constant. The [manuscript](docs/paper.pdf) draws on the minimum-priority rule of [Broder](https://doi.org/10.1109/SEQUEN.1997.666900), random translates as in [Jardón-Sánchez and coauthors](https://arxiv.org/abs/2502.11622), and selector estimates of [Bavarian and coauthors](https://doi.org/10.4086/toc.2020.v016a012) and [Angel and Spinka](https://arxiv.org/abs/1903.00632). [Chen](https://hexagonmath.org/abs/2612.00238v1) treats agreement for prescribed intersection sizes.

The [companion article](docs/virtual.pdf) draws on [Bowen's periodic approximation](https://arxiv.org/abs/math/0304344) and [generator matchings](https://doi.org/10.2140/gt.2009.13.3021). [Piantadosi](https://doi.org/10.3934/dcds.2008.20.725) gives a linear criterion for periodic colorings. [Li](https://hexagonmath.org/abs/2612.07733v1) explains a coset reduction for finite-type constraints and formalizes a domino problem. The [Zenodo work on strongly irreducible subshifts](https://zenodo.org/records/24962501) concerns periodic points with prescribed patterns. The finite-cell programs here use orientation data and cyclic phases to control classes of unbounded size. [Chazottes and coauthors](https://arxiv.org/abs/1011.2442) supply the obstruction for binary fields on the square lattice.

The [integer period bound](https://doi.org/10.1016/0022-314X(77)90054-3) is due to Newman. See [Łaba and Zakharov](https://arxiv.org/abs/2406.14824) for stronger period results and [Frankl, Kupavskii and Sagdeev](https://arxiv.org/abs/2203.03873) for packing densities of triples. The [integer tiling library](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/IntegerTiling/Periodicity.lean) is an independent Lean treatment of periodicity. The free-group argument here uses a direct finite-window proof.

Codex (GPT-6) assisted with research, mathematical proofs, writing, Lean formalization and testing. Independent automated review considered the mathematical arguments and principal Lean statement types. Expert review remains open.

The project follows the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. Verification uses Python, Lean, Mathlib, Comparator, Nanoda and verified Con-Ron.

## Run log

On 29 December 2026 source review began at 04:43 UTC. The local statements were pinned at 04:49 UTC. The finite enumeration, route and library audits passed by 04:54 UTC. The [public draft](https://github.com/vltanh/network-science-open-questions/pull/181) gives the degree-four counterexample and the cyclic group family.

The study of universal bounds and invariant partitions began at 08:24 UTC. Commits `8d396bbf`, `b9b95848`, `fd71f5d0`, `93321af1`, `3cbd8582` and `225f6959` record statement baselines for the general family, comparison, limit region, bond laws and quantitative bounds. The extracted archive passed a fresh build, the dependency and axiom audits and kernel replay by 11:06 UTC. Token usage and cost were not measured.

Work on finite programs for virtually free groups began at 09:13 UTC on 29 December 2026. Commits `65a8ad20`, `1551259f` and `f582521f` record the statement baselines for the programs, cubic example and pattern projection. Independent automated review covered their definitions, proofs and manuscript. The combined archive passed a fresh build, axiom checks and kernel replay by 12:30 UTC.

Work on the rank-two example began at 12:33 UTC on 29 December 2026. Commits `343c607d`, `8615ae6f`, `f8d66580` and `cd9e5eb3` record the statement baselines. Independent automated review covered the tiling criterion, quantitative bounds, exact threshold, finite permutation action and manuscript. The extracted archive passed a fresh build, metadata checks, the axiom audit and kernel replay by 13:30 UTC.
