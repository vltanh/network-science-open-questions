# Credits

Vincent A. Traag, Ludo Waltman and Nees Jan van Eck posed the [quality question](https://doi.org/10.1038/s41598-019-41695-z). The-Anh Vu-Le's [approximation manuscript](https://github.com/vltanh/lean4-leiden-quality/blob/230a7af8fb1b7793fe10fc5459873c1b8931f353/docs/paper/main.pdf) supplies the literal answer, the bounds from splits and merges, and the path example used here for fractional cover equality. The [Lean formalization of Leiden](https://github.com/formal-network-science/lean4-leiden/blob/b81b2c01d50de3dd81d659397be0e42a90276f72/Leiden/Bounds/Optimality.lean#L193-L211) proves the minimum at the singleton partition.

The-Anh Vu-Le directs this project. Codex (GPT-6) assisted with research, proof development, formalization, computations and writing. Independent automated review examined the low-degree cases, cover constraints and equality examples. Expert review remains open.

The package uses Lean and Mathlib and follows the [formalize-math-paper skill](https://github.com/vltanh/formalize-math-paper), version 4.8.3. The checks use Python's standard library, Lean, Nanoda and verified Con-Ron.

## Run log

The branch opened on 28 December 2026 at 23:43 UTC. The cover and degree statements were pinned at 23:51 UTC, and the sharpened degree and double-star statements by 23:58 UTC. The manuscript routes and proof audit passed on 29 December at 00:02 UTC. Token use and cost for this question were not measured.
