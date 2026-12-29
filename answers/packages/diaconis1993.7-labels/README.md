# Spectral comparison for labelled exclusion with occupied swaps

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/LabelShift/comparator.json) · [Credits](CREDITS.md)

The [question](../../../questions/diaconis1993.7.json) concerns a proposal made by a particle. Either endpoint can initiate an exchange when both are occupied. The transition matrix satisfies $D(I-P)=H_G+S_G$. Here $D$ is the occupied degree sum, $H_G$ is projected interchange with one clock per edge and $S_G$ consists of ordinary interchange blocks on the induced occupied graphs.

For $r$ distinct labels on $n$ sites let $p=\min(r,\lfloor n/2\rfloor)$, and let $\Lambda$ denote the largest graph Laplacian eigenvalue. A comparison by paths and a sharp reverse bound give

$$\alpha H_{K_n}\preceq H_G\preceq\frac{\Lambda}{n-p+1}H_{K_n}.$$

Sharpness on the right concerns the ordinary interchange term. Matching edges with small complete-graph perturbations approach equality. Section 4 retains the extra blocks and their masses to bound every ordered transition eigenvalue, including on nonregular graphs. The complete graph has an exact spectrum indexed by horizontal strips. Section 5 classifies the occurrence of eigenvalue $-1$ and gives quantitative bounds using odd closed walks.

Lean covers the exchange decomposition, path inequalities, diagram estimate and spectral subspace comparisons. The [formal scope](docs/alignment.md) identifies the hypotheses and separate manuscript arguments.

## Verification

Use the [pinned Lean toolchain](lean/lean-toolchain), Python 3.11 or later and NumPy. The spectral tests were run with NumPy 2.5.5. Run these commands in the package directory.

~~~sh
sha256sum -c MANIFEST.sha256
OPENBLAS_NUM_THREADS=1 python3 -B checks/levels.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract [the archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [tests](checks/levels.py) compute proposals directly, enumerate diagrams and compare exact matching vectors. Numerical checks on paths, cycles, stars and weighted complete graphs compare ordered spectra inside each label type with tolerance $2\cdot10^{-8}$. An exact graph search tests parity on connected simple graphs through order five.
