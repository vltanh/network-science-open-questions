# Credits

[Cristopher Moore and M. E. J. Newman](https://doi.org/10.1103/PhysRevE.62.7059) posed the question. [Newman, Jensen and Ziff](https://doi.org/10.1103/PhysRevE.65.021904) gave the higher-dimensional bond equations. [Turova and Vallier](https://doi.org/10.1002/rsa.20287) treated the giant component for bond percolation with independent additional edges. [Antunović and Veselić](https://arxiv.org/abs/0707.1089) give the sharpness and cluster tail inputs. The manuscript cites the related rank-one models, numerical estimates and local asymptotics.

[Invert.lean](lean/ShortcutLaw/Invert.lean) uses the proof of Lagrange inversion from [the site coefficient package](../moore2000-exact.1-sites/lean/SiteClusters/Invert.lean), with its namespace and imports adapted to this project. The archive contains the proof source. It does not rely on a separate build of that package.

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with source research, mathematics, proofs, computations and writing. Independent automated review examined the inversion, zero-size convention, exponential tilt and local limit argument. Expert mathematical review remains open.

The project uses Lean and Mathlib and follows the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. Checks use the Python standard library, Lean, Nanoda and verified Con-Ron.

## Run log

On 29 December 2026 source research preceded the statement pin at 03:24 UTC. The library audit, proof correspondence and computation checks passed by 03:33 UTC. Token usage and cost were not measured.
