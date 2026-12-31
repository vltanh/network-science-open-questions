# Credits

The-Anh Vu-Le directs Formal Network Science and is the paper’s contributor on Hexagon. Codex (GPT-6) assisted with research, proofs, writing and verification. Independent automated review covered the bisection reductions, the calibrated cut bound and its sparse realization, overlap and the semidefinite rounding algorithm. Expert review is open.

[Garey, Johnson and Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1) give Simple Max Cut hardness in Theorem 1.2. Their proof of Theorem 1.3 uses padding by isolated vertices and complementation to pass to bisection. The density reduction uses blocks to enforce a bisection despite allowing unequal sets and unused vertices.

The project uses Lean, Mathlib and the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper). Comparison uses Lean, Nanoda and verified Con-Ron.

## Run log

Research on 29 December 2026 UTC used Charikar's paper and the primary sources listed in the manuscript. The bisection statements were pinned at 05:06 UTC with the proof dependency audit, axiom audit and finite checks by 05:18 UTC. Work from 06:39 to 09:37 UTC covered approximation, the complement degree boundary, overlap and independent checks. Cost and token usage were not measured.
