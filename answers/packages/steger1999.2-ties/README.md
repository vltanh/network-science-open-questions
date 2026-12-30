# Exact probability ties in the Steger–Wormald sampler

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/steger1999.2.json) · [Scope of verification](docs/alignment.md) · [Credits](CREDITS.md)

For every fixed degree at least two, take a uniform pair of independent labeled simple regular graphs of the same order. The draft proposes that the probability of an exact tie in their Steger–Wormald output probabilities tends to zero. The argument also treats draws from the sampler and intervals of likelihood ratios whose widths decay faster than every inverse power. Independent expert review remains open.

The [numbered results](docs/paper_routes.tsv) in Lean cover finite weight comparisons, transport of words under an incidence correspondence, deterministic bounds for summing over rank scales, partial couplings, and a limit criterion for interval probabilities. The application to regular graphs requires the manuscript's likelihood expansion, graph constructions, estimates on unmatched terms, short cycle limit and proof of the hypotheses of that criterion.

## Reproduction

In this directory, use Python 3.11 or later and the Lean toolchain pinned in [lean-toolchain](lean/lean-toolchain). Run the finite checks and extract the archive to a fresh directory on disk.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/orders.py
python3 -B checks/switch.py
mkdir -p "$HOME/.local/state/agent-scratch"
replay=$(mktemp -d -p "$HOME/.local/state/agent-scratch" OrderTies.XXXXXXXX)
unzip -q submission.zip -d "$replay"
(cd "$replay" && lake build)
python3 -B checks/replay.py "$replay"
```

The calculations compare exact rational probabilities from point pairings and residual degree recursion. The switching tests enumerate small frontiers. The replay compares shared definitions, theorem dependencies and manuscript labels, audits axioms and checks the [challenge](lean/palomar/OrderTies/Challenge.lean) against the [solution](lean/palomar/OrderTies/Solution.lean) using the [comparator](lean/palomar/OrderTies/comparator.json), Nanoda and verified Con-Ron. The archive contains the Lean project with its dependency manifest. The build needs the pinned dependencies and the matching kernel executables.

To typeset the manuscript, run `tectonic docs/paper.tex` in a working copy.
