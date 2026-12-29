# Credits

Paul Erdős and Alfréd Rényi ask about the chromatic number in the uniform sparse graph. Dimitris Achlioptas, Ehud Friedgut, Assaf Naor, Amin Coja-Oghlan, Dan Vilenchik and their collaborators established threshold and concentration results described in the [manuscript](docs/paper.pdf). P. M. Aronow and Patrick Lopatto, and separately Gaia Carenini, give convergence arguments in recent preprints. See the [Aronow and Lopatto formalization](https://github.com/pmaronow/q-colorability-palomar/blob/f31c25fbba9ecf72305de746ec1b64c8be327f26/Challenge.lean).

The occupation proof builds on Mingchang Liu's class growth, tilting and identification methods. David B. Wilson gives the bystander argument for a lower bound on the transition width. Boris Pittel, Joel Spencer and Nicholas Wormald, and Svante Janson and Malwina J. Luczak, provide the core results. The tree calculation uses Janson's orthogonal decomposition. Section 12 of the [companion](docs/extensions.pdf) states its assumptions from Chan Tin Ping's warning analysis. See the [related threshold formalization](https://github.com/ChanTinPing/QRS/blob/e252a7b8938d3393b3fc03cacb0f7000fa6e7265/Palomar/ER/Challenge.lean).

The-Anh Vu-Le directs the project and maintains the repository. Codex (GPT-6) assisted with the literature search, mathematics, manuscript, computations and Lean formalization.

The numerical intervals use FLINT and Arb through python-flint. The formal proofs use Lean and Mathlib. The comparator checks exports with Lean, Nanoda and verified Con-Ron. The catalogue records mathematical and statement reviews separately.
