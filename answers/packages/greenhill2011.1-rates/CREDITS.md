# Credits

Catherine Greenhill posed the rate question and proved the original directed switching bound. The proof uses the three-row theorem of Weibo Fu, Qian Qin and Guanyang Wang, the projection method of Mark T. Short and Guangqian Zhao, the permutation comparison of Sawyer Jack Robertson and the shuffle estimates of Laurent Saloff-Coste and Jessica Zúñiga. The sparse cell argument and Lean proofs draw on the answer to cooper2019.2. The discounted fluctuation proofs draw on the answer to cooper2019.3.

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with source research, spectral and probabilistic arguments, the manuscript, Lean proofs and exact checks. Independent automated review covered the projection sums, the triple cells, the likelihood estimate, the singular-value argument, the manuscript and the formal statements. Expert review remains open.

The formalization uses Lean 4 and Mathlib. The audit derives from the formalize-math-paper skill version 4.8.3. Replay uses Lean, Nanoda and verified Con-Ron.

## Run log

On 28 December 2026 source research began at 11:04 UTC. The gap proof went to independent review at 11:08 UTC and the total variation bounds at 11:10 UTC. The initial statements were pinned at 11:13 UTC before the proofs. Review identified the incidence factor in the conditional variance. A second-moment strengthening for arbitrary accuracy was pinned at 11:16 UTC before its proofs. The library audit passed at 11:17 UTC. Manuscript and dependency checks passed at 11:23 UTC and finite tests at 11:24 UTC. Token use and monetary cost were not measured.
