#!/usr/bin/env python3
"""Write the question data that the Formal Network Science site reads from this repository.

    python tools/catalogue/site.py                         write site/questions/
    python tools/catalogue/site.py --check                 fail when an export is out of date
    python tools/catalogue/site.py --snapshot <site>       also write the site's copy, <site>/data/questions/
    python tools/catalogue/site.py --check --snapshot <site>  check both copies

site/questions/<hub>.json gives each paper of the hub its questions in order, each with where the
paper poses it, its status, what is known now, its Lean formalizations, and the answers that settle
or advance it: the works each rests on (a draft of this repository named as one), who made it, its
Lean formalizations with who made them, and the checks of each stage, by whom and of what kind. site/questions/answered.json gives each paper the questions of other
papers that it answers. The site reads these files from GitHub and falls back on its copy.
"""
import argparse
import json
import re
import sys
import tomllib
from collections import defaultdict
from pathlib import Path

from model import ROOT, Derived, current, independent, load
from papers import load_papers

REPOSITORY = "https://github.com/vltanh/network-science-open-questions"
ORDER = ("resolution", "partial_answer", "correction", "alternative_proof", "extension")


def as_text(obj):
    """An item to a line, a short list of plain values kept on its line, as the site's other data."""
    text = json.dumps(obj, ensure_ascii=False, indent=1)
    return re.sub(r"\[\s*((?:[^\[\]{}\s][^\[\]{}]*?)?)\s*\]", lambda m: "[" + re.sub(r",\s+", ", ", m.group(1)) + "]", text) + "\n"


# the checks of each stage, by the record they check
STAGES = {
    "answers": (("paper", "mathematical_review"),),
    "relationships": (("fit", "answer_fidelity"),),
    "answer_formalizations": (("statement", "answer_statement_fidelity"), ("kernel", "kernel_verification"),
                              ("proof", "proof_fidelity")),
    "question_formalizations": (("elaboration", "statement_elaboration"), ("statement", "question_statement_fidelity")),
}
SHOWN_ROLES = {"author": "by", "formalizer": "by", "director": "directed by"}


class Provenance:
    """Who made a record and how far each stage of it has been checked, as the site shows them."""

    def __init__(self, data):
        self.data = data
        self.checks = defaultdict(list)
        for a in data["assessments"].values():
            self.checks[a["type"], a["target_id"]].append(a)

    def credits(self, record):
        people = self.data["contributors"]
        return [{"name": people[c["contributor"]]["name"], "role": SHOWN_ROLES[c["role"]],
                 "type": people[c["contributor"]]["type"]}
                for c in record["credits"] if c["role"] in SHOWN_ROLES]

    def stages(self, kind, target_id):
        people = self.data["contributors"]
        out = {}
        for stage, check in STAGES[kind]:
            found = []
            for a in sorted(self.checks[check, target_id], key=lambda a: a["date"], reverse=True):
                who = people.get(a["verifier_id"], {})
                found.append({k: v for k, v in {
                    "outcome": a["outcome"], "by": who.get("name", a["verifier_id"]), "type": who.get("type"),
                    "date": a["date"], "note": a["note"], "evidence": a["evidence"],
                    "independent": independent(self.data, a), "earlier": not current(self.data, a)}.items()
                    if v is not None})
            if found:
                out[stage] = found
        return out

    def lean(self, kind, f):
        lakefile = ROOT / f["package"] / "lakefile.toml"
        name = tomllib.loads(lakefile.read_text(encoding="utf-8")).get("name") if lakefile.exists() else None
        entry = {"name": name or Path(f["package"]).parent.name, "url": f"{REPOSITORY}/tree/main/{f['package']}",
                 "credits": self.credits(f), "stages": self.stages(kind, f["id"])}
        return {k: v for k, v in entry.items() if v not in ({}, [])}


def answer_entry(answer, rel, papers, derived, prov, formalized):
    """An answer as the site lists it under a question, with its scope, works, makers,
    Lean formalizations and checks."""
    works = []
    for source in answer["sources"]:
        if "paper" in source:
            p = papers[source["paper"]]
            cited = {"title": p["title"], "url": p["url"], "authors": p["authors"], "year": str(p["year"])}
        else:
            c = source["citation"]
            cited = {"title": c["title"], "url": c["url"], "authors": c.get("authors"), "year": str(c.get("year") or "")}
        works.append({k: v for k, v in {**cited, "shows": source.get("shows")}.items() if v})
    own = "package" in answer and not answer["sources"]
    if own:
        works.append({"title": answer["title"], "url": f"{REPOSITORY}/tree/main/{answer['package']}",
                      "shows": answer["statement"], "draft": True})
    entry = {
        "relation": rel["type"], "scope": rel["scope"],
        "publication": answer["publication"], "check": derived.check[rel["id"]],
        "works": works, "credits": prov.credits(answer),
        "package": f"{REPOSITORY}/tree/main/{answer['package']}" if "package" in answer and not own else None,
        "lean": [prov.lean("answer_formalizations", f) for f in formalized],
        "stages": {**prov.stages("answers", answer["id"]), **prov.stages("relationships", rel["id"])},
    }
    return {k: v for k, v in entry.items() if v not in (None, [])}


def number(qid):
    return int(qid.rsplit(".", 1)[1])


def build(data, papers):
    derived = Derived(data)
    prov = Provenance(data)
    formalized = defaultdict(list)
    for f in sorted(data["formalizations"].values(), key=lambda f: f["id"]):
        formalized[f["target_type"], f["target_id"]].append(f)
    posed = defaultdict(list)
    for q in data["questions"].values():
        if "paper" in q["source"]:
            posed[q["source"]["paper"]].append(q)
    by_hub = defaultdict(dict)
    for pid in sorted(papers, key=lambda pid: (papers[pid]["repo"], papers[pid]["family_id"], papers[pid]["order"])):
        p = papers[pid]
        by_hub.setdefault(p["repo"], {})  # every hub gets its file, with or without questions
        if not posed[pid]:
            continue
        entries = []
        for q in sorted(posed[pid], key=lambda q: number(q["id"])):
            counted = sorted((r for r in derived.links[q["id"]] if derived.counts(r)), key=lambda r: ORDER.index(r["type"]))
            listed = [answer_entry(data["answers"][rel["answer_id"]], rel, papers, derived, prov,
                                   formalized["answer", rel["answer_id"]]) for rel in counted]
            status = derived.status(q["id"])
            entries.append({k: v for k, v in {
                "id": q["id"], "text": q["statement"], "kind": q["kind"],
                "tag": "problem" if q["source"]["part"] == "open_problem" else "direction",
                "state": None if status == "open" else status, "at": q["source"]["location"],
                "answer": q.get("known"),
                "lean": [prov.lean("question_formalizations", f) for f in formalized["question", q["id"]]],
                "by": listed}.items() if v})
        by_hub[p["repo"]][f"{p['repo']}/{pid}"] = entries

    answered = defaultdict(list)
    for rel in data["relationships"].values():
        if not derived.counts(rel):
            continue
        q = data["questions"][rel["question_id"]]
        poser = q["source"].get("paper")
        for source in data["answers"][rel["answer_id"]]["sources"]:
            pid = source.get("paper")
            if pid and pid != poser:
                answered[f"{papers[pid]['repo']}/{pid}"].append({
                    "id": q["id"], "type": rel["type"], "text": q["statement"],
                    **({"paper": f"{papers[poser]['repo']}/{poser}"} if poser else {})})
    answered = {key: sorted({json.dumps(x, sort_keys=True): x for x in rows}.values(), key=lambda x: x["id"])
                for key, rows in sorted(answered.items())}
    return by_hub, answered


def files(data, papers):
    by_hub, answered = build(data, papers)
    out = {f"{repo}.json": as_text(rows) for repo, rows in by_hub.items()}
    out["answered.json"] = as_text(answered)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true", help="check the exports instead of writing them")
    parser.add_argument("--snapshot", type=Path, help="the site's checkout, to include its copy of the files")
    args = parser.parse_args()
    directories = [ROOT / "site" / "questions"]
    if args.snapshot:
        directories.append(args.snapshot / "data" / "questions")
    wanted = files(load(), load_papers())
    for directory in directories:
        present = {p.name for p in directory.glob("*.json")}
        extra = sorted(present - wanted.keys())
        if args.check:
            stale = sorted(name for name, text in wanted.items()
                           if name not in present or (directory / name).read_text(encoding="utf-8") != text)
            if stale or extra:
                sys.exit(f"{directory} is out of date: " + ", ".join(stale + extra))
            print(directory, "is up to date")
            continue
        directory.mkdir(parents=True, exist_ok=True)
        for name, text in wanted.items():
            (directory / name).write_text(text, encoding="utf-8")
        for name in extra:
            (directory / name).unlink()
        print("wrote", directory)


if __name__ == "__main__":
    main()
