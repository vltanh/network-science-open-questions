# Credits

The-Anh Vu-Le directs the project and is the author of the [disconnection paper](docs/paper.pdf) and the [short-cycle paper](docs/cycles.pdf). Codex (GPT-6) assisted with the literature search, proofs, Lean formalization, computational checks and writing. Independent automated review examined the mathematical statements, the reservation argument, exposure estimates, control of small and macroscopic cuts, the terminal recurrence and the passage to the limiting laws. Independent automated review of the companion covered the schedule bound, profile equations, Catalan limit, marked approximation and comparison declarations. Expert review remains open.

[Wormald](https://doi.org/10.1017/CBO9780511721335.010) states the cubic conjecture. [Ruciński and Wormald](https://doi.org/10.1017/S1446788700003591) report the simulations and prove asymptotic connectedness. Their [analysis of the saturation probability](https://doi.org/10.1214/25-AAP2274) identifies the leading obstruction to saturation in each parity class.

[Harangi and Márton](https://arxiv.org/abs/2612.10804) derive the fixed-time cycle intensity and ask about termination. [Ruciński and Wormald](https://doi.org/10.1214/aoap/1034625259) establish the degree-two marginal law and give the reference value for the numerical triangle test.

The project follows [formalize-math-paper](https://github.com/vltanh/formalize-math-paper), version 4.8.3. The proofs use Lean and Mathlib. Verification uses Comparator, Nanoda, verified Con-Ron and Python. The [audit](lean/scripts/Audit.lean) identifies its source and license.

## Run log

On 29 December 2026, source review began at 04:55 UTC. The initial comparison statements were pinned at 05:01 UTC and the analytic estimates and finite tests passed by 05:09 UTC.

Review of the general degree process began at 07:49 UTC. The finite graph targets were pinned at 08:56 UTC. The direct proof of divergence on the inverse-square scale compiled at 09:10 UTC. The terminal error bounds and interval calculation passed by 09:23 UTC. Each group of probability statements was committed before its proof. The cut, disconnection, component and exterior laws passed kernel checks by 11:27 UTC. The conditioned shape statement was pinned at 11:38 UTC. By 11:40 UTC the proof audit, dependency comparison and replays with Lean, Nanoda and verified Con-Ron passed. Aggregate agent time, token use and cost for this question were not measured.

The short-cycle investigation began alongside the disconnection analysis on 29 December 2026. The companion formalization began at 11:47 UTC. The terminal moment bounds passed kernel replay by 12:23 UTC, the mixed factorial limits by 13:02 UTC, the weighted count law by 13:11 UTC and the Catalan limits by 13:30 UTC. The extracted archive passed a clean build, the axiom audit and kernel replay by 13:45 UTC.
