# Theoretical open questions in network science

This repository records the open questions that papers in network science pose, what has become of them since (published results and the drafts of this repository) and the Lean formalizations of both. Browse them on the [Formal Network Science site](https://formal-network-science.github.io/#questions), which reads them from here.

- [Questions](questions/CATALOGUE.md), [answers](answers/CATALOGUE.md), [relationships](relationships/CATALOGUE.md), [formalizations](formalizations/CATALOGUE.md), [assessments](assessments/CATALOGUE.md) and [contributors](contributors/CATALOGUE.md)
- The [catalogue specification](docs/CATALOGUE.md) and the [contribution guide](CONTRIBUTING.md)

## Tools

```sh
python -m pip install -r tools/catalogue/requirements.txt
python tools/catalogue/validate.py
python tools/catalogue/index.py
python tools/catalogue/index.py --output catalogue-index.json
```

The validator checks the records, the links between them and the paper list, which it reads from GitHub. The index prints statistics, or writes every record with what it implies: the status of each question, its links and their check levels, the questions each paper poses and answers, and the records of each package.

## Citation and license

If Formal Network Science contributed to your research, cite the project and the specific results you used. See [CITATION.cff](CITATION.cff).

[Apache License 2.0](LICENSE). External works retain their original terms.
