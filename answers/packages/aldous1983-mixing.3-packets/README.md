# Uniform mixing bounds for the overhand shuffle with a variable mean packet length

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Comparator](lean/palomar/PacketMix/comparator.json)

For a deck of $n$ cards, cut every gap independently with probability $1/K$ and reverse the order of the packets. [Aldous's example](../../../questions/aldous1983-mixing.3.json) allows $2\le K\le n/2$. The draft proposes bounds uniform in that parameter for any fixed total variation threshold strictly between zero and one.

$$
c\big(K+(n/K)^2\big)\log n
\le \tau(\varepsilon)
\le C\big(K\log n+(n/K)^2\big)\log^2 n .
$$

The minimum mixing time has exponent $2/3$ in $n$. The exact order for varying $K$ remains open. With $K$ fixed, [Pemantle](https://doi.org/10.1007/BF01048267) and [Jonasson](https://doi.org/10.1214/105051605000000692) give the sharp order and [Jiang](https://arxiv.org/abs/2610.00137v1) proposes a cutoff location.

The local comparison uses the effect of moving a cut by one gap. A random matching compared with the shuffle at a later time reaches pairs of cards initially far apart. Averaging over that time separates the cost of the matching from the time the cards need to meet.

## Verification

Run from this directory with Python 3.11 or later and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/packets.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build extract [the Lean archive](submission.zip) in an empty directory, run `lake build` there and `python3 -B checks/replay.py /path/to/extracted/project` here. The replay checks allowed axioms and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [finite checks](checks/packets.py) enumerate cuts, track surviving adjacencies, compare both deck conventions and test entropy projections under concentrated and diffuse laws. Packet counts and drift tests use exact arithmetic. Eigenfunction and entropy calculations use floating point with explicit tolerances. The [scope report](docs/alignment.md) describes the mathematical statements and the parts of the argument outside Lean. See [credits](CREDITS.md) for sources and review.
