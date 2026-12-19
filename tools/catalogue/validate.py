#!/usr/bin/env python3
"""Check the records against their schemas, the links between them and the paper list.

It checks structure and references, not mathematics. The paper list is read from GitHub.
"""
import json
import sys

from jsonschema import Draft202012Validator, FormatChecker

from model import COLLECTIONS, MACHINE_CHECKS, QUESTION_CHECKS, ROOT, current, load
from papers import load_papers

SEMANTIC_OUTCOMES = ("passed", "minor_discrepancy", "substantive_discrepancy")
MACHINE_OUTCOMES = ("passed", "failed")


def problems(data, papers, root=ROOT):
    """Every problem found, as text. Shapes are checked first; links only once every shape holds."""
    found = []
    for directory, kind in COLLECTIONS.items():
        schema = json.loads((root / "schemas" / f"{kind}.schema.json").read_text(encoding="utf-8"))
        validator = Draft202012Validator(schema, format_checker=FormatChecker())
        for rid, record in data[directory].items():
            found += [f"{directory}/{rid}: {e.message}" for e in validator.iter_errors(record)]
    if found:
        return found

    def need(condition, message):
        if not condition:
            found.append(message)

    people = data["contributors"]
    hubs = {p["hub"] for p in papers.values()}

    def texts(rid, *values):
        for value in values:
            need(value.count("$") % 2 == 0, f"{rid}: mathematics goes between pairs of dollar signs")

    def credited(rid, record):
        for c in record["credits"]:
            need(c["contributor"] in people, f"{rid}: unknown contributor {c['contributor']}")

    def package(rid, path):
        p = (root / path).resolve()
        inside = any(p.is_relative_to((root / base).resolve()) for base in ("answers/packages", "formalizations"))
        need(inside and p.is_dir(), f"{rid}: {path} is not a package directory under answers/packages/ or formalizations/")

    def listed(rid, source):
        if "paper" in source:
            need(source["paper"] in papers, f"{rid}: paper {source['paper']} is not in the paper list")

    for qid, q in data["questions"].items():
        credited(qid, q)
        texts(qid, q["statement"], q.get("known", ""))
        source = q["source"]
        listed(qid, source)
        if "original" in source:
            for author in source["original"]["authors"]:
                need(people.get(author, {}).get("type") == "human", f"{qid}: an original question's authors are registered humans")
        need(("paper" in source) != ("hub" in q), f"{qid}: a question names its hub exactly when it has no listed paper")
        need("family" not in q or "hub" in q, f"{qid}: a family goes with a hub")
        need("hub" not in q or q["hub"] in hubs, f"{qid}: unknown hub {q.get('hub')}")
        for related in q["related_questions"]:
            need(related["id"] in data["questions"] and related["id"] != qid, f"{qid}: unknown related question {related['id']}")

    for aid, a in data["answers"].items():
        credited(aid, a)
        texts(aid, a["statement"], *(s.get("shows", "") for s in a["sources"]))
        for source in a["sources"]:
            listed(aid, source)
        if "package" in a:
            package(aid, a["package"])
        if a["publication"] == "published":
            need(a["sources"], f"{aid}: a published answer cites its sources")
        else:
            need(a["sources"] or "package" in a, f"{aid}: a draft has a package or cites its sources")
        need((a["standing"] == "superseded") == ("superseded_by" in a), f"{aid}: superseded_by goes with the standing superseded")
        if "superseded_by" in a:
            need(a["superseded_by"] in data["answers"] and a["superseded_by"] != aid, f"{aid}: unknown superseding answer")
        for reference in a["references"]:
            if not reference.startswith(("https://", "http://")):
                package(aid, reference)
        for dependency in a["dependencies"]:
            need(dependency in data["answers"] and dependency != aid, f"{aid}: unknown dependency {dependency}")

    for rid, rel in data["relationships"].items():
        credited(rid, rel)
        texts(rid, rel["scope"])
        need(rel["question_id"] in data["questions"], f"{rid}: unknown question {rel['question_id']}")
        need(rel["answer_id"] in data["answers"], f"{rid}: unknown answer {rel['answer_id']}")
        need(rid == f"{rel['question_id']}--{rel['answer_id']}", f"{rid}: a relationship's ID is <question>--<answer>")

    for fid, f in data["formalizations"].items():
        credited(fid, f)
        package(fid, f["package"])
        need(f["target_id"] in data[f["target_type"] + "s"], f"{fid}: unknown {f['target_type']} {f['target_id']}")

    for cid, c in data["assessments"].items():
        check, who = c["type"], people.get(c["verifier_id"])
        machine = check in MACHINE_CHECKS
        need(who is not None, f"{cid}: unknown verifier {c['verifier_id']}")
        need(who is None or (who["type"] == "machine") == machine,
             f"{cid}: machine checks come from machine contributors, the others from humans or AI")
        need(c["outcome"] in (MACHINE_OUTCOMES if machine else SEMANTIC_OUTCOMES), f"{cid}: outcome {c['outcome']} does not fit {check}")
        if check == "mathematical_review":
            need(c["target_id"] in data["answers"], f"{cid}: a mathematical review targets an answer")
        elif check == "answer_fidelity":
            need(c["target_id"] in data["relationships"], f"{cid}: an answer-fidelity check targets a relationship")
        else:
            f = data["formalizations"].get(c["target_id"])
            expected = "question" if check in QUESTION_CHECKS else "answer"
            need(f is not None and f["target_type"] == expected, f"{cid}: {check} targets a formalization of a {expected}")
    return found


def main():
    data = load()
    found = problems(data, load_papers())
    for message in found:
        print(message)
    if found:
        sys.exit(f"{len(found)} problems")
    earlier = sum(1 for a in data["assessments"].values() if not current(data, a))
    print("Catalogue validation passed:", {k: len(v) for k, v in data.items()}, "assessments of an earlier revision:", earlier)


if __name__ == "__main__":
    main()
