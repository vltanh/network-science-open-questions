# Credits

S. L. Hakimi posed the realization problem. Hassler Whitney gives the rank decomposition. James Oxley and Suijie Wang give the block bound via connected matroids. Amotz Bar-Noy, Toni Böhnlein, David Peleg, Yingli Ran and Dror Rawitz state A. Ramachandra Rao’s criterion for simple cacti. Zdeněk Dvořák, Natasha Morrison, Jonathan A. Noel, Sergey Norin and Luke Postle give the multigraph path estimate and the deletion method behind the rounded bound. Andrii Arman and Sergei Tsaturian formulated the fixed-size prediction and gave bounds and constructions. See the [bibliography](docs/paper.pdf#page=54).

The [bond-count draft](https://github.com/vltanh/network-science-open-questions/tree/4a2e3909ac338b8feedb7f6db274812a58585511/answers/packages/hakimi1962.4-bonds) gives the terminal triangle construction on page 10. The basic matrix and residual realization arguments in [Matrix](lean/HakimiCircuits/Matrix.lean) and [Attain](lean/HakimiCircuits/Attain.lean) draw on its Matrix module.

The-Anh Vu-Le directs the project and maintains the repository. Codex (GPT-6) assisted with literature searches, mathematical arguments, the manuscript, finite checks and Lean development. The mathematical claims remain subject to independent review.

Lean and Mathlib provide the formal framework. Lean, Nanoda and Con-Ron check the proof exports. The finite checks use the Python standard library.
