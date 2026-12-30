# Credits

Paul Erdős and Alfréd Rényi ask about the chromatic number in the uniform sparse graph. Dimitris Achlioptas, Ehud Friedgut, Assaf Naor, Amin Coja-Oghlan, Dan Vilenchik and their collaborators established threshold and concentration results described in the [manuscript](docs/paper.pdf). P. M. Aronow and Patrick Lopatto, and separately Gaia Carenini, give convergence arguments in recent preprints. See the [Aronow and Lopatto formalization](https://github.com/pmaronow/q-colorability-palomar/blob/f31c25fbba9ecf72305de746ec1b64c8be327f26/Challenge.lean).

Mingchang Liu asks the width and restart questions and develops the class growth, tilting, identification and leaf arguments. David B. Wilson gives the lower bound on the width by conditioning on bystanders. Ross J. Kang and Colin McDiarmid describe positive-budget thresholds and the thinning comparison. The excess estimate uses the connected cut bound of Nguyen van Ngoc and Zsolt Tuza. Boris Pittel, Joel Spencer and Nicholas Wormald study small cores and the emergence of a giant core.

The companion uses core results of Pittel, Spencer and Wormald and of Svante Janson and Malwina J. Łuczak. The tree calculation uses Janson's orthogonal decomposition. Section 12 of the [companion](docs/extensions.pdf) states its assumptions from Chan Tin Ping's warning analysis. See the [related threshold formalization](https://github.com/ChanTinPing/QRS/blob/e252a7b8938d3393b3fc03cacb0f7000fa6e7265/Palomar/ER/Challenge.lean).

The-Anh Vu-Le directs the project and maintains the repository. Codex (GPT-6) was used extensively for literature searches, mathematical development, writing, computations, Lean proofs and automated review. No human verification is claimed.

The numerical intervals use FLINT and Arb through python-flint. The formal proofs use Lean and Mathlib. The comparator checks exports with Lean, Nanoda and verified Con-Ron. The catalogue records mathematical and statement reviews separately.
