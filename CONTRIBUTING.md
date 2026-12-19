# Contributing to Formal Network Science

The [Formal Network Science project](https://github.com/formal-network-science) welcomes questions, literature answers, original results, Lean formalizations and assessments. The [catalogue specification](docs/CATALOGUE.md) describes the records. Cite the original mathematical authors, and cite the project when it contributes to your research.

## A pull request

Submit one independently attributable contribution per pull request: a question, an answer with its relationships, a formalization, or an assessment.

- **A question** names the listed paper that poses it, where the paper poses it, whether it is an open problem or further work, and the paper's words. It takes the next free number among its paper's questions. An original question names its registered human authors, its date and its context.
- **An answer** states its result. A draft keeps its manuscript, code, executable checks and Lean project together under `answers/packages/<package>/`. A published answer cites the works it rests on, by their paper ID when the paper is listed. Record a published resolution apart from a new extension of it.
- **A relationship** links the answer to each question it bears on, with its type and its scope: how far the answer goes, and what of a compound question stays open.
- **A formalization** gives its package, the pinned toolchain and dependencies, and the target declarations. A formalization of an answer bridges its Lean statements to the manuscript's.
- **An assessment** gives its note, evidence, outcome and revision, and is the verifier's own work.

Write mathematics in TeX between dollar signs, and name a package of this repository by its path, except in a question's summary of what is known, which says "a draft on GitHub". Use an existing question ID when the source and scope match. Do not claim that something compiles unless it was built, and do not infer fidelity from compilation.

## Credit

Every record lists its contributors with their roles: `author`, `director`, `formalizer`, `claimant` or `curator`. Register a contributor before crediting them, and obtain consent before adding a person. Name AI tools as contributors in the roles they performed. The authors of a published work appear in its citation. Distinguish mathematical authorship, formalization and curation.

## Checks

```sh
python -m pip install -r tools/catalogue/requirements.txt
python tools/catalogue/format.py
python tools/catalogue/validate.py
python -m unittest discover -s tools/catalogue
```

`format.py` writes each record to `<collection>/<id>.json` in schema order. A pull request leaves `site/questions/` alone: the maintainer regenerates it after merging with `python tools/catalogue/site.py`.

## License

Apache-2.0 applies to the material of this repository, subject to existing upstream terms. Registering a reference leaves the external work under its original terms. See [LICENSE](LICENSE).
