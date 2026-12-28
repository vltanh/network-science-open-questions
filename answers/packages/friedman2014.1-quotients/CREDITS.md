# Credits

Joel Friedman records Noga Alon’s quotient suggestion. Friedman and David-Emmanuel Kohler pose the nonbipartite construction problem. The [manuscript](docs/paper.pdf) uses the Cayley graphs and quaternion factorization of Alexander Lubotzky, Ralph Phillips and Peter Sarnak, and cites the girth calculations of Norman Biggs and A. G. Boshier. [Xizhi Liu’s formalization](https://github.com/xliu2022/LPS1988Ramanujan-Lean/tree/6221bfc67d95a3fa9071700016df982da1d6ca7f) concerns the LPS spectral input. The quotient proofs here are independent of that library.

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with research, mathematical arguments, the manuscript, Lean development and exact checks. Independent Codex (GPT-6) review covered the quotient, conjugacy calculation, arithmetic witness, growth of the number of vertex orbits and formal statements. Expert review remains open.

The formalization uses Lean and Mathlib. The audit derives from the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. Verification uses the Python standard library, Lean, Nanoda and verified Con-Ron.

## Run log

Research began on 28 December 2026 at 11:33 UTC. Independent review of the proof arrived at 11:39 UTC. The formal statements were pinned at 11:41 UTC and reviewed at 11:42 UTC. The finite examples and integer moment test ran at 11:45 UTC. The manuscript build, Lean build, axiom audit and dependency checks ran at 11:49 UTC.
