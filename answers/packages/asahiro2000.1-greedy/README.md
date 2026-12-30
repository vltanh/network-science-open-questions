# Minimum degree peeling with a fixed output size

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Graph checks](checks/greedy.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/GreedyPeel/comparator.json) · [Credits](CREDITS.md)

[Asahiro, Iwama, Tamaki and Tokuyama](../../../questions/asahiro2000.1.json) ask how badly repeated minimum degree deletion can perform on a simple unweighted graph when it stops at exactly $k$ vertices. The ratio is optimum divided by the retained edge count, maximized over inputs and legal choices at ties.

For $\sqrt n\le k\le c n^{3/4}$ put $y=k^2/(n-k)$. The draft gives the ratio up to additive $O_c(1/\sqrt y)$ as

$$
2(n/k-1)\frac{h}{h+1}\left(1-\frac{h}{2y}\right),
\qquad h=\min\{i\in\mathbb Z_{>0}:i^2+3i+1\ge2y\}.
$$

For $n=k^2$ and $k\ge6$ it is exactly $k/2$. For $k/\sqrt n\to\infty$ in the window, the gap below $2(n/k-1)$ is asymptotic to $2\sqrt2\,n^{3/2}/k^2$. At $k\sim c n^{3/4}$ this gap tends to $2\sqrt2/c^2$. Thus agreement to leading order here coexists with failure of the additive tightness criterion on p. 205 of the source.

## Reproduction

~~~sh
python3 -B checks/greedy.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The graph checks use the Python standard library. They follow all reachable tie choices through order six, realize the reverse recurrence by inserting vertices into nearly regular graphs, check the endpoint, and evaluate the formula and construction by exact arithmetic. The printed decimal column reports the main term.

The Lean comparison covers insertion, recurrence, outside degree sums and integer optimization. The construction, transfer to the optimal set, exact endpoint and asymptotic conclusions are manuscript arguments. Expert review remains open.

To check the [archive](submission.zip), extract it into an empty directory, run `lake build` there and run `python3 -B checks/replay.py /path/to/extracted/project` here. Replay uses Lean, Nanoda and verified Con-Ron.
