# Credits

[Noga Alon, András Gyárfás and Miklós Ruszinkó](https://web.math.princeton.edu/~nalon/PDFS/agr6.pdf) suggested the quadratic improvement and introduced a count of short paths between selected vertices. [Elena Grigorescu](https://doi.org/10.1002/jgt.10122) studied cycles. The asymptotic application uses the [degree-diameter theorem](https://arxiv.org/abs/2608.03965v1) of Wouter Cames van Batenburg and Samuel Korsky.

The shifted determinant method comes from [Garbe](https://arxiv.org/abs/2611.26037v1) and the [preprint contributed by Henriksson](https://hexagonmath.org/abs/2612.07673v1). The projection argument in Section 8 permits arbitrarily high degrees after augmentation. [Davis](https://github.com/1337isnot1337/solved-conjectures/blob/5b1601ddf9c2a678fc1e33853ee688c4e4812666/results/moore-fixed-radius/diameter-three/SEQUENCES.md) treats the defect without added edges.

The-Anh Vu-Le directs the project and contributes the deposit. Generative AI (Codex, GPT-6) was used extensively for research, proofs, writing, Lean formalization and verification. Independent automated review examined the actual-degree quantifiers, the connected construction, the mixed-path estimate and the interpolation above the Moore bound. No human verification is claimed.

The project uses Lean, Mathlib and the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. The comparison uses Lean, Nanoda and verified Con-Ron.

## Imported proofs

The library [LeanPool/MooreBound](lean/LeanPool/MooreBound/) contains the dependency closure of [Theorem11FromProposition31](https://github.com/LeanPool/lean-pool/tree/a3e4cc573623451cc675ac2a927dd881d8324e51/LeanPool/MooreBound) at Lean Pool revision `a3e4cc573623451cc675ac2a927dd881d8324e51`. It is a port of [wewantmoore](https://github.com/woutercvb/wewantmoore/tree/d59bd80ea93fabb9faf769e790ab47692645e022) by Wouter Cames van Batenburg and Samuel Korsky and includes work by PrimeNumberTheoremAnd contributors. Their copyright notices appear in the source files. The [Apache 2.0 license](lean/LICENSE) applies. The local Mathlib compatibility edit in Wiener.lean uses `Set.ne_empty_iff_nonempty` in `limiting_fourier_lim3`.

## Run log

Research began on 29 December 2026 at 02:32 UTC. Statements were pinned at 02:38 UTC. The proof audit and route checks passed at 02:50 UTC. Cost and token usage for this question were not measured.

On 29 December 2026 the augmentation statements were pinned at `a6cfca7b`. The kernel comparisons for the augmented Moore bound, the excess estimate, the connected construction and the asymptotic theorem passed.

On 30 December 2026 the comparison included the explicit cubic saving, the cost near the Moore bound, interpolation by vertex duplication and the exact saving criterion. Independent automated readings checked the correspondence with the source and the proofs. The recorded research times cover shared sessions. Token use and cost were not metered per result.
