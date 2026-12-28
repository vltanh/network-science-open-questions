# Credits

David J. Aldous posed the cube question. Tomas Rokicki, Herbert Kociemba, Morley Davidson and John Dethridge supplied the exact sphere counts. Horace Pan and Risi Kondor describe the representation matrices. The [manuscript](docs/paper.pdf) identifies the prior results on sampling, hitting times, spectral gaps and mixing estimates.

The-Anh Vu-Le directs the project. Codex (GPT-6) assisted with the research, proof, manuscript, verification programs and Lean development. Independent Codex (GPT-6) review covered the local word reductions, direct-sum product estimate, averaging over sorted faces, translation symmetry and dimension cutoff. Expert review remains open.

The project uses Lean and Mathlib. The audit derives from the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. The checks use Python, NumPy, C++, Lean, Nanoda and verified Con-Ron.

## Run log

Research began on 28 December 2026 at 05:45 UTC. The statement baseline was pinned at 06:05 UTC. The initial library audit passed at 06:08 UTC. The full integer matrix verification with local NumPy and a C++17 compiler took about 136 seconds, with maximum scaled defect 21780887384. Elapsed time through package preparation was about 45 minutes including interruption and concurrent review. Total agent time, token counts and monetary cost were not measured.
