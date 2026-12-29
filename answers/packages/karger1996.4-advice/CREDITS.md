# Credits

[David Karger](https://people.csail.mit.edu/karger/Papers/thesis.pdf) and [David Karger and Clifford Stein](https://doi.org/10.1145/234533.234534) pose the global minimum cut question. The cited work of V. Ramachandran concerns knowing a terminal cut. [Sleator and Tarjan](https://doi.org/10.1016/0022-0000(83)90006-5) supply dynamic trees and acyclic flow conversion. The rounding argument uses [Kang and Payor](https://arxiv.org/abs/1507.08139).

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with research, the proof, manuscript and verification. Independent automated review examined the cut families, projection of arbitrary optimum flows, threshold ties and invalid queries. Expert review remains open.

The project uses Lean, Mathlib and the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. Comparison uses Lean, Nanoda and verified Con-Ron.

## Run log

On 29 December 2026 UTC the Lean statements were pinned before proof construction. The Lean build, axiom audit and manuscript dependency check passed by 06:21. The finite tests including the threshold tie passed at 06:25. Cost and token usage for this question were not measured.
