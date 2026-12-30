# Credits

The-Anh Vu-Le directs Formal Network Science. Codex (GPT-6) assisted with the literature search, mathematical arguments, manuscript, Lean development and checks at his request. The project uses [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) version 4.8.3. Independent automated review examined the restriction to a maximal terminal segment, the packing argument, the size of the logarithmic gain and the connected construction. Expert review remains open.

[Steger and Wormald](https://doi.org/10.1017/S0963548399003867) introduced the sampler and asked about exceptional graphs. [The-Anh Vu-Le](https://hexagonmath.org/abs/2612.11281v1) supplied the smooth estimate, threshold analysis and terminal clique bounds. The order, tilt and joint graph proofs are used at [this revision](https://github.com/vltanh/network-science-open-questions/tree/177295240152f36493e7ffe6645085bc489aed50/answers/packages). The boundary computation in `checks/Pack.lean` adapts `EdgeOrders.Maximal`. The comparison scripts use the companion replay code.

[Liebenau and Wormald](https://doi.org/10.4171/JEMS/1355) give the regular enumeration input. The connectivity proof iterates a construction from [Bhasker, Samad and West](https://doi.org/10.1007/BF02986667) starting with a graph of [Harary](https://doi.org/10.1073/pnas.48.7.1142).

## Run log

On 30 December 2026 UTC the companion archives and joint comparison replayed before the packing comparison. The standalone targets preceded proof development. The graph statements passed kernel comparison by 02:07 UTC. Token usage and cost were not measured.
