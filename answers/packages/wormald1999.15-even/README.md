# Cycle parity and contiguity of random regular graph superpositions

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/EvenFactors/comparator.json) · [Credits](CREDITS.md)

For even $n$ and fixed $d\ge3$, the draft proposes an affirmative answer to [Wormald's question](../../../questions/wormald1999.15.json). Give each simple two-factor weight $u$ per even cycle and $v$ per odd cycle, with fixed $u,v\ge0$ and $u+v>0$. Superpose this factor with an independent uniform $(d-2)$-regular graph and condition the union to be simple. The resulting and uniform simple $d$-regular laws are mutually contiguous.

The requested uniform even-cycle law has $(u,v)=(1,0)$. Superposing two uniform perfect matchings conditioned on disjointness gives $(2,0)$ because of the alternating assignments on each even cycle.

[Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P009475/v/1/paper.pdf#page=2) claims the uniform even-cycle comparison for a class of superpositions allowing several such factors. The independent argument here permits distinct weights for even and odd cycles with a uniform regular complement, including the odd-cycle law $(0,1)$.

The draft uses a scalar overlap estimate and keeps the parity of every shared path. [Lean](docs/alignment.md) verifies the recurrence, variance, curvature and constant identities and the transfer of mutual contiguity through conditioning and projection. The pairing analysis and probabilistic application are manuscript proofs.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/parity.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract the [archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [exact tests](checks/parity.py) compare direct weighted pairing moments against the counts obtained by classifying overlaps. They also check insertion of even units in weighted cycle completions.
