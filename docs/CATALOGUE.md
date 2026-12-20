# Catalogue

## Records

The catalogue is a set of JSON records, one to a file, each named `<collection>/<id>.json`. The [schemas](../schemas/) give their fields.

| Collection | A record is |
| --- | --- |
| `questions/` | a question that a paper poses, or an original question |
| `answers/` | a result that bears on questions: a draft of this repository, another author's preprint or a published work |
| `relationships/` | the claim that an answer bears on a question, and how far |
| `formalizations/` | a Lean formalization of a question or an answer |
| `assessments/` | a check of an answer, a relationship or a formalization |
| `contributors/` | a person, AI tool or machine service credited on a record or making a check |

`python tools/catalogue/format.py` writes records in this form: it splits arrays into one record per file, names each file by its ID and orders the keys as the schema does.

A draft's manuscript, code, checks and Lean project live together under `answers/packages/<package>/`. A formalization that stands alone lives under `formalizations/<package>/`, with its Lean source in `lean/` and its Palomar files in `palomar/`.

## Text

Statements, `known`, scopes and what a source `shows` are plain text with mathematics in TeX between dollar signs, as in `$O(n^{k/2-\epsilon})$`; the site sets it with KaTeX. A package of this repository is named by its path, `answers/packages/<package>`, and the site links it; a question's `known` says "a draft on GitHub" instead, and leaves the path to the answer.

## Questions and papers

A question names the paper that poses it by the paper's ID in the paper list of Formal Network Science: the papers of each hub's `catalog/papers.toml`, for the hubs that `collection/repos.toml` of [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) lists. The list gives the paper's title, authors, year, link, hub and family. The question gives where the paper poses it (`location`), whether it is an open problem or further work (`part`), the paper's words (`quote`) and the question itself (`statement`).

A question from a paper outside the list gives a full `citation` with its `hub` and `family`. An original question gives its registered human authors, its date and its context.

A question's ID is its paper's ID followed by its number among the paper's questions. IDs are permanent: a new question takes the next free number and no question is renumbered. `known` says what is known of the question now. `related_questions` links two questions, with the relation `same_question` when two papers pose the same one.

## Answers

An answer is a `draft` or `published`. A draft written here has a `package`. Another author's preprint is a draft that cites its `sources`. A published answer cites the published works it rests on: each by its paper ID when the paper is listed and by a citation otherwise, with where in the work (`location`) and what the work shows (`shows`).

An answer's `standing` is `current` until it is `disputed`, `withdrawn` or `superseded`. A superseded answer names the answer that replaces it in `superseded_by`. `dependencies` lists the answers whose results it uses. `references` lists other works by URL, and other packages of this repository by path.

## Relationships

A relationship says that an answer bears on a question. Its ID is `<question>--<answer>`, its `type` says how the answer bears on the question and its `scope` says how far it goes.

| Type | The answer |
| --- | --- |
| `resolution` | settles the question; a counterexample that settles a conjecture is a resolution |
| `partial_answer` | settles part of it, such as a restricted model, a special case or a bound |
| `extension` | goes beyond a question that is already settled |
| `alternative_proof` | proves a known resolution another way |
| `correction` | corrects an earlier claim about the question |

A relationship is a record of its own because it is a claim of its own. The answer states a result; the relationship claims that the result settles this question to this extent. An answer can bear on several questions, and a relationship can be added without changing its answer.

## Status

The index derives the status of each question, and no record stores it. A relationship counts unless a current check of it finds a substantive discrepancy, or its answer's standing is not `current`. Among the relationships that count:

- a resolution by a published answer makes the question `solved`;
- otherwise, a resolution by a draft makes it `claimed`;
- otherwise, a partial answer makes it `partial`;
- otherwise the question is `open`.

Extensions, alternative proofs and corrections leave the status as it is. Each relationship that counts carries its check level: `unchecked`, `checked` when a check passed, or `independently_checked` when a check by someone independent of the work passed.

## Credits

`credits` lists who contributed to a record and in what role: `author`, `director`, `formalizer`, `claimant` or `curator`. A contributor's `type` is `human`, `ai` or `machine`. The authors of a published work appear in its citation and are not contributors.

Curation, which is finding, recording and linking, is not part of the work itself. A contributor credited on a record only as its curator is independent of it.

## Assessments

| Type | Target | It checks |
| --- | --- | --- |
| `mathematical_review` | answer | the mathematics of the result |
| `answer_fidelity` | relationship | that the answer bears on the question as the type and scope say |
| `question_statement_fidelity` | formalization of a question | the Lean statement against the question |
| `answer_statement_fidelity` | formalization of an answer | the Lean statements against the result |
| `proof_fidelity` | formalization of an answer | the formal proof against the argument of the manuscript |
| `statement_elaboration` | formalization of a question | that Lean accepts the statement |
| `kernel_verification` | formalization of an answer | the proofs, with the pinned toolchain, and their axioms |

An alternative formal proof can pass the statement and kernel checks and still differ from the manuscript's argument.

An assessment records its verifier, outcome, date, explanatory note, evidence and revision. The revision pins `source_commit`, the commit that holds the checked files, and `target_sha256`, a hash of the checked records. Machine checks come from machine contributors, with the outcome `passed` or `failed`. The other checks come from humans or AI tools, with the outcome `passed`, `minor_discrepancy` or `substantive_discrepancy`. A disagreement is recorded as an assessment of its own.

An assessment is current while its hash matches the records. The hash covers what a check depends on: a question's statement and source; an answer's statement, package, sources and dependencies; a relationship's question, answer, type and scope; a formalization's target, package, declarations, toolchain and dependencies. Text such as `known`, credits and links can change without voiding a check. An assessment is independent when its verifier holds no credit on the checked records except as curator. A record with no assessment of a type is unchecked for that type.

## Trust

The validator checks shapes and references, not mathematics. Every record reaches `main` through the maintainer's review, and that review decides which records and assessments are accepted. Neither a merge nor an assessment establishes a result: a result is published or it is a draft, and the checks say how far it has been examined.

## Tools

```sh
python -m pip install -r tools/catalogue/requirements.txt
python tools/catalogue/validate.py                                # records, links and the paper list
python tools/catalogue/index.py                                   # statistics
python tools/catalogue/index.py --output catalogue-index.json     # every record with what it implies
python tools/catalogue/format.py                                  # one record per file, in schema order
python tools/catalogue/site.py                                    # site/questions/, which the site reads
python -m unittest discover -s tools/catalogue
```

The index adds each question's status and links, the questions that each paper poses and answers, and the records that use each package.

## The site

The [Formal Network Science site](https://formal-network-science.vltanh.me/#questions) reads `site/questions/` from GitHub: `<hub>.json` gives each paper of a hub its questions, with their status, what is known now, their Lean formalizations, and the answers that settle or advance them: the works each rests on, who made it, its Lean formalizations with who made them, and the checks of each stage with the checker's name and kind; `answered.json` gives each paper the questions of other papers that it answers. These files are generated. Pull requests leave them alone, and the maintainer regenerates them after merging:

```sh
python tools/catalogue/site.py                                     # write site/questions/
python tools/catalogue/site.py --check                             # fail when it is out of date
python tools/catalogue/site.py --snapshot ../formal-network-science.github.io          # refresh both copies
python tools/catalogue/site.py --check --snapshot ../formal-network-science.github.io  # check both copies
```

The site keeps a copy in its `data/questions/`, which it shows when GitHub fails or is slow.
