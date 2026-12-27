# Credits

S. L. Hakimi posed the problem. The cut-set convention follows Hakimi and J. G. Bredeson. Frank Simon, Peter Tittmann and Martin Trinks give the partition bound, and James Oxley and Suijie Wang give the circuit bounds used on the dual cycle matroid. The minimum uses results on support by Todd G. Will and Heather Hulett, complexity by Hulett, Will and Gerhard J. Woeginger, and tree realizability by Fedor Pakovich and Alexander K. Zvonkin. The [bibliography](docs/paper.pdf#page=29) identifies the graph and subtree results used throughout.

The basic matrix, degree and residual realization lemmas in [Matrix](lean/HakimiBonds/Matrix.lean) draw on Network, Trail and Residual in the [block-count package](https://github.com/vltanh/network-science-open-questions/tree/fbf10173c5a721127f43129455646dadacfa1ead/answers/packages/hakimi1962.6-separable-parts). Its connected block maximum supplies the parameter in Theorem 4. Interval pairing, color matching and the triangle test in [the solver](checks/bonds.py) use constructions from that package.

The-Anh Vu-Le directs the project and maintains the repository. Codex (GPT-6) assisted with literature searches, mathematical arguments, the manuscript, finite checks and Lean development. The mathematical claims remain subject to independent review.

Lean and Mathlib provide the formal framework. Lean, Nanoda and Con-Ron check the proof exports. The finite tests use the Python standard library.
