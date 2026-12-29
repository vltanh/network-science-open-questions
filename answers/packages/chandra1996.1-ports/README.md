# A random-word threshold for dense universal traversal sequences

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Word test](checks/ports.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/PortParity/comparator.json) · [Credits](CREDITS.md)

For $n=4q$ or $4q-1$ and $d=\lfloor n/2\rfloor-1$, a word of $\lfloor 2^{-18}q^4\rfloor$ independent uniform letters has probability $O(1/q)$ of being universal. The obstruction works on a single connected simple regular graph from a single start, varying local port labels. At $d\ge\lfloor n/2\rfloor$ a length $O(n^3\log n)$ suffices with high probability by the resistance bound of Chandra et al.

[The original question](../../../questions/chandra1996.1.json) concerns the shortest successful word. Its sharp threshold remains open. Even a vanishing success probability allows exceptional words. The draft gives a deterministic test that can reject a word by constructing a missed edge and switching it into a cut. The random argument relies on a geometric law for excursions that need not hold for prescribed letters.

## Checks

Run from this directory using Python 3.11 or later and the toolchain in `lean/lean-toolchain`.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/ports.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The Python checks compare the affine systems with direct walks for all words of lengths zero through five at $q=3$ with cyclic port orders. They include immediate reversals, complementary returns and vertical flips. They evaluate the signed exit equations exactly on an interior of size two and verify constructed port tables and missed cuts at $q=10,18,26$ for seeded words of length $\lfloor q^4/32\rfloor$. The seeded tests provide examples only.

To test a word in Python, import `find` from `checks.ports` and call `find(q, vertical, n, word)` with `vertical` equal to zero or one. The degree is $2q-2+\mathrm{vertical}$. Use $q\ge3$, $n\ge2q+d+1$, even $dn$ and letters from zero through $d-1$. A returned pair contains a port table and starting vertex witnessing failure. A result of `None` leaves the word undecided.

To check a fresh copy, extract [submission.zip](submission.zip) in an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` here. Lean, Nanoda and verified Con-Ron check the finite algebraic statements. The graph construction, excursion analysis, probability bounds and asymptotic conclusions remain manuscript arguments.
