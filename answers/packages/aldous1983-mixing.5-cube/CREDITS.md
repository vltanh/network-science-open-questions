# Credits

David J. Aldous posed the cube question. Tomas Rokicki, Herbert Kociemba, Morley Davidson and John Dethridge supplied the exact sphere counts. Horace Pan and Risi Kondor describe the representation matrices. The [manuscript](docs/paper.pdf) identifies the prior results on sampling, hitting times, spectral gaps and mixing estimates.

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with the research, proof, manuscript, verification programs and Lean development. Independent Codex (GPT-6) review covered the local word reductions, direct-sum product estimate, averaging over sorted faces, translation symmetry, dimension cutoff, tableau multiplication and matrix certificates. Expert review remains open.

The project uses Lean and Mathlib. The audit derives from the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. The checks use Python, NumPy, C++, Lean, Nanoda and verified Con-Ron.

## Run log

Research began on 28 December 2026 at 05:45 UTC. The statement baseline was pinned at 06:05 UTC. The initial library audit passed at 06:08 UTC. The independent check of multiplication order and the coordinate and tableau tests took place at 06:33 UTC. The full Gram calculation with local NumPy and a C++17 compiler takes about three minutes. Elapsed time through package preparation was about 50 minutes including interruption and concurrent review. Total agent time, token counts and monetary cost were not measured.
