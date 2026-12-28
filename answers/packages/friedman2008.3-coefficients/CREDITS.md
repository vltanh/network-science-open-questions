# Credits

Joel Friedman posed the coefficient problem and developed the selective trace expansion. The [manuscript](docs/paper.pdf) cites his earlier principal term calculation and the related work of David Kohler, Chi-Fang Chen, Jorge Garza-Vargas, Joel A. Tropp and Ramon van Handel. The counting estimates use the related drafts on marked walks and cycle indicators.

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with research, mathematical arguments, the manuscript, Lean development and exact checks. Independent Codex (GPT-6) review covered the cancellation test, contracted graphs, degree bound and entry and exit factors. Expert review remains open.

The formalization uses Lean and Mathlib. The audit derives from the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. Verification uses the Python standard library, Lean, Nanoda and verified Con-Ron.

## Run log

Research began on 28 December 2026 at 10:46 UTC. The formal statements were pinned at 10:55 UTC. The first review arrived at 10:57 UTC. The walk enumeration with unrestricted repeated arc counts ran at 11:04 UTC. The manuscript build ran at 11:05 UTC. The Lean build, axiom audit and dependency checks ran at 11:06 UTC.
