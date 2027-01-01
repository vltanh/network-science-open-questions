# Credits

Persi Diaconis and Laurent Saloff-Coste posed [the comparison question](https://doi.org/10.1214/aoap/1177005359) in (6.6). The [unit-rate identity and network reduction](https://doi.org/10.1090/S0894-0347-10-00659-4) are due to Pietro Caputo, Thomas M. Liggett and Thomas Richthammer. The calculation with the square of a signed sum of transposition differences draws on [Filippo Cesi](https://doi.org/10.1080/00927872.2014.975349).

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with research, proofs, writing, formalization and verification. Independent automated review covered the pendant example, the degree comparisons, occupation fibers, weighted centering and sharpness. Expert review remains open.

The project uses Lean and Mathlib and follows the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. Computation uses Python's standard library. The comparison uses Lean, Nanoda and verified Con-Ron.

## Run log

Research began on 29 December 2026 at 00:23 UTC. The comparison statements were pinned at 00:28 and 00:33 UTC. The manuscript dependency check and proof audit passed at 00:39 UTC. Token usage and cost for this question were not measured.

On 1 January 2027 UTC the comparison used the occupied degrees and a componentwise extension of tests, with a contraction estimate in the large-degree regime. The transition operators and the relation between the free-center inequalities and the second eigenvalues were checked in Lean. A clean build from the submission archive passed source, axiom and comparator checks at 10:37 UTC. The proof dependencies were checked against the manuscript.
