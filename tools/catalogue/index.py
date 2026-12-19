#!/usr/bin/env python3
"""Statistics of the catalogue, and the index of its records with what the records imply.

    python tools/catalogue/index.py                      statistics
    python tools/catalogue/index.py --output index.json  the full index

The index adds to each question its status and its links (relationship, answer, type, check level),
to each paper the questions it poses and the questions it answers, and to each package the records
that use it.
"""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from model import Derived, current, independent, load


def summarize(data, derived):
    return {
        "records": {key: len(rows) for key, rows in data.items()},
        "question_status": Counter(derived.status(q) for q in data["questions"]),
        "answers": Counter(f"{a['publication']} / {a['standing']}" for a in data["answers"].values()),
        "relationships": Counter(f"{r['type']} / {derived.check[r['id']]}" for r in data["relationships"].values()),
        "formalization_targets": Counter(f["target_type"] for f in data["formalizations"].values()),
        "assessments": Counter(
            " / ".join((a["type"], data["contributors"][a["verifier_id"]]["type"], a["outcome"],
                        "current" if current(data, a) else "earlier revision"))
            for a in data["assessments"].values()),
    }


def build_index(data, derived):
    formalized = defaultdict(list)
    for f in data["formalizations"].values():
        formalized[f["target_type"], f["target_id"]].append(f["id"])
    answered = defaultdict(list)
    for rel in data["relationships"].values():
        answered[rel["answer_id"]].append(rel["id"])

    questions = {}
    for qid, q in data["questions"].items():
        links = [{"relationship": r["id"], "answer": r["answer_id"], "type": r["type"], "check": derived.check[r["id"]],
                  "counts": derived.counts(r)} for r in sorted(derived.links[qid], key=lambda r: r["id"])]
        questions[qid] = {**q, "status": derived.status(qid), "links": links,
                          "formalization_ids": sorted(formalized["question", qid])}
    answers = {aid: {**a, "relationship_ids": sorted(answered[aid]), "formalization_ids": sorted(formalized["answer", aid])}
               for aid, a in data["answers"].items()}
    relationships = {rid: {**r, "check": derived.check[rid]} for rid, r in data["relationships"].items()}
    assessments = {cid: {**c, "current": current(data, c), "independent": independent(data, c)}
                   for cid, c in data["assessments"].items()}

    papers = defaultdict(lambda: {"poses": [], "answers": []})
    for qid, q in data["questions"].items():
        if "paper" in q["source"]:
            papers[q["source"]["paper"]]["poses"].append(qid)
    for rel in data["relationships"].values():
        for source in data["answers"][rel["answer_id"]]["sources"]:
            if "paper" in source:
                papers[source["paper"]]["answers"].append(
                    {"question": rel["question_id"], "answer": rel["answer_id"], "type": rel["type"]})

    packages = defaultdict(lambda: {"answers": [], "formalizations": [], "questions": set()})
    for a in data["answers"].values():
        if "package" in a:
            entry = packages[a["package"]]
            entry["answers"].append(a["id"])
            entry["questions"].update(data["relationships"][r]["question_id"] for r in answered[a["id"]])
    for f in data["formalizations"].values():
        packages[f["package"]]["formalizations"].append(f["id"])

    return {**data, "questions": questions, "answers": answers, "relationships": relationships,
            "assessments": assessments,
            "papers": {pid: papers[pid] for pid in sorted(papers)},
            "packages": {path: {k: sorted(v) for k, v in packages[path].items()} for path in sorted(packages)}}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--output", type=Path, help="write the full index to this path")
    args = parser.parse_args()
    data = load()
    derived = Derived(data)
    if args.output is None:
        print(json.dumps(summarize(data, derived), indent=2, sort_keys=True))
    else:
        text = json.dumps(build_index(data, derived), ensure_ascii=False, indent=2, sort_keys=True)
        args.output.write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
