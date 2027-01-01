# Credits

Paul W. Holland and Samuel Leinhardt posed the [question on differential attractiveness](https://doi.org/10.1080/01621459.1981.10477598). The [manuscript](docs/paper.pdf) gives sources for the degree tests, reciprocal effects, sparse Poisson calibration and multinomial occupancy limits. The [companion analysis](https://github.com/vltanh/network-science-open-questions/tree/280bd63d25a29515902933448e7bf2bc42c19593/answers/packages/holland1981.1-reciprocity) supplies the product-margin identity and finite distribution comparison.

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with research, proof development, computation, exposition, Lean formalization and review. Independent automated reviews examined the projection, profile curvature, replacement bounds, sparse likelihoods, exceptional mean, variance adjustment and collision law. Expert mathematical review remains open.

The project uses Lean, Mathlib and the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper). The checks use Python's standard library, Lean, Nanoda and verified Con-Ron.

## Run log

Research began on 28 December 2026 at 06:01 UTC. The comparison statements were pinned at 15:57 UTC. The manuscript and proof routes were checked at 16:03 UTC and the finite tests at 16:04 UTC. The interval includes pauses. Token usage and monetary cost for this question were not measured.

On 1 January 2027 UTC the mathematical checks covered the explicit law on loopless dyads, the size of the chi-square error and the lower boundaries of the normal approximations. The likelihood, Poisson series and normal comparison proofs in Lean passed independent replay from the archive at 07:14 UTC. The finite tests included exact transportation on margins with empty sites and high-precision likelihood comparisons.

On 1 January 2027 UTC the series proof of the positive crossing and the explicit remainder estimates was checked against the Poisson probabilities. The theorem statements were pinned at 08:15 UTC. The derivative and bias estimates passed independent replay with the network likelihood and comparison bounds.

On 1 January 2027 UTC the independent checks covered the projection kernel, the full likelihood expansion, the exact Poisson coupling and the limiting laws. The theorem statements for the graph criteria and sparse calibrations were frozen before their comparison with the library. The archive passed a clean build, the library axiom audit and isolated replay with Lean, Nanoda and verified Con-Ron. The projection, likelihood and calibration tests included the fixed mutual pairs and the small-mean variance asymptotics.
