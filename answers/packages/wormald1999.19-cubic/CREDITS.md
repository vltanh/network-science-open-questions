# Credits

The-Anh Vu-Le directs the project and is the author of the [manuscript](docs/paper.pdf). Codex (GPT-6) assisted with the literature search, proofs, Lean formalization, computational checks and writing. Independent automated review examined the mathematical statements, the reservation argument, exposure estimates, control of small and macroscopic cuts, the terminal recurrence and the passage to the limiting laws. Expert review remains open.

[Wormald](https://doi.org/10.1017/CBO9780511721335.010) states the cubic conjecture. [Ruciński and Wormald](https://doi.org/10.1017/S1446788700003591) report the simulations and prove asymptotic connectedness. Their [analysis of the saturation probability](https://doi.org/10.1214/25-AAP2274) identifies the leading obstruction to saturation in each parity class.

The project follows [formalize-math-paper](https://github.com/vltanh/formalize-math-paper), version 4.8.3. The proofs use Lean and Mathlib. Verification uses Comparator, Nanoda, verified Con-Ron and Python. The [audit](lean/scripts/Audit.lean) identifies its source and license.

## Run log

On 29 December 2026, source review began at 04:55 UTC. The initial comparison statements were pinned at 05:01 UTC and the analytic estimates and finite tests passed by 05:09 UTC.

Review of the general degree process began at 07:49 UTC. The finite graph targets were pinned at 08:56 UTC. The direct proof of divergence on the inverse-square scale compiled at 09:10 UTC. The terminal error bounds and interval calculation passed by 09:23 UTC. Each group of probability statements was committed before its proof. The cut, disconnection, component and exterior laws passed kernel checks by 11:27 UTC. The conditioned shape statement was pinned at 11:38 UTC. By 11:40 UTC the proof audit, dependency comparison and replays with Lean, Nanoda and verified Con-Ron passed. Aggregate agent time, token use and cost for this question were not measured.
