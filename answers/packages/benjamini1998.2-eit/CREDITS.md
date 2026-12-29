# Credits

The-Anh Vu-Le directs Formal Network Science and is the paper’s contributor on Hexagon. [Benjamini, Pemantle and Peres](https://arxiv.org/pdf/math/9701227#page=15) credit Rick Durrett for the question. Their second moment argument and [Kesten's block construction](https://www.statslab.cam.ac.uk/~grg1000/books/hammfest/13-hk.pdf) are starting points for the [manuscript](docs/paper.pdf). [Balister, Bollobás and Riordan](https://arxiv.org/abs/1402.0834) discuss pivotal changes in enhancement comparisons. [Benjamini, Gurel-Gurevich and Peled](https://arxiv.org/abs/1201.3261) discuss percolation with limited independence.

Codex (GPT-6) assisted with literature searches, mathematical proofs, writing, Lean formalization and testing. Independent automated review considered the mathematical arguments and the principal Lean statements. The manuscript awaits expert review.

The project follows the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. Verification uses Python, Lean, Mathlib, Comparator, Nanoda and verified Con-Ron.

## Run log

On 29 December 2026 the source review began at 04:28 UTC. The parity statements were pinned at 04:33 UTC and their checks passed by 04:40 UTC. The [public draft](https://github.com/vltanh/network-science-open-questions/pull/176) gives the strict lattice inequality by a parity perturbation.

The study of signed tests, optimal rates and transitive graphs began at 07:31 UTC. Commits `8efecf6d`, `c29320d5` and `07a695e6` record statement baselines for the finite comparison, infinite path thresholds and dimension-three bound. The extracted archive passed a fresh build, the dependency and axiom audits and kernel replay by 09:06 UTC. Token usage and cost were not measured.
