# Credits

David J. Aldous posed the [question about varying packet lengths](https://www.numdam.org/item/SPS_1983__17__243_0/). The [paper](docs/paper.pdf) uses Ben Morris's conditional entropy method and finite spectrum and variance estimates of Yunjiang Jiang. Robin Pemantle and Johan Jonasson established the fixed-parameter order.

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with source research, proof development, Lean, checks and writing. Independent automated reviews examined the local comparison, boundary cases, meeting estimate, entropy argument, lower bounds and formal statements. Expert review remains open.

The proofs use Lean and Mathlib. The audit derives from the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. The checks use Python's standard library, Lean, Nanoda and verified Con-Ron.

## Run log

Research began on 28 December 2026 at 04:12 UTC. The Lean statements were pinned at 04:53 UTC and 05:01 UTC. Review at 05:09 UTC identified the need for the real-parameter estimate on the inner packet extensions. The finite regression tests passed at 05:10 UTC. Token usage and monetary cost were not measured.
