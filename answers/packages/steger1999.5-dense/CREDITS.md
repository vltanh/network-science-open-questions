# Credits

The-Anh Vu-Le is the author and project maintainer. Codex (GPT-6) assisted with literature research, mathematical arguments, manuscript preparation, Lean proofs and verification at his request. The project uses [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) version 4.8.3. Independent automated review examined the sampler law, enumeration scale, moment bounds, terminal likelihood estimates and extremal examples. Independent expert review remains open.

[Steger and Wormald](https://doi.org/10.1017/S0963548399003867) introduced the algorithm and path comparison. [Wormald](https://doi.org/10.1017/CBO9780511721335.010) and [Kim and Vu](https://doi.org/10.1007/s00493-006-0037-7) discussed the pointwise range. [Bayati, Kim and Saberi](https://doi.org/10.1007/s00453-009-9340-1) used residual centering and a one-sided likelihood bound. The [paper](docs/paper.pdf) cites the project manuscripts on total variation and pointwise error at revision `3b81f168`.

[Liebenau and Wormald](https://arxiv.org/abs/1702.08373v3) supply the regular enumeration input. [Harary](https://doi.org/10.1073/pnas.48.7.1142) and [Bhasker, Samad and West](https://doi.org/10.1007/BF02986667) give the constructions used for the connected targets. For switching and simplicity estimates see [McKay](https://users.cecs.anu.edu.au/~bdm/papers/icm2010.pdf) and [Janson](https://arxiv.org/abs/math/0609802).

## Run log

On 29 December 2026 UTC the initial project ran from 06:08 to 06:21. Work on the joint paper began at 07:31. Statement baselines preceded proof development. The joint likelihood comparisons passed kernel replay at 13:24. A clean build from the source archives with pinned dependencies ran from 13:32 to 13:36. Finite Python checks, Lean and Mathlib builds, axiom audits and comparisons with Lean, Nanoda and verified Con-Ron passed. Token use and cost were not measured.
