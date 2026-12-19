"""Loading the catalogue, the hashes that assessments pin, and what the index derives from the
records: the status of each question, the check level of each relationship and the independence of
each assessment."""
import hashlib
import json
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
COLLECTIONS = {
    "questions": "question",
    "answers": "answer",
    "relationships": "relationship",
    "formalizations": "formalization",
    "assessments": "assessment",
    "contributors": "contributor",
}
MACHINE_CHECKS = ("statement_elaboration", "kernel_verification")
QUESTION_CHECKS = ("question_statement_fidelity", "statement_elaboration")
POSITIVE = ("passed", "minor_discrepancy")

# The fields an assessment depends on. Display text, credits and links added later change none of
# them, so they leave every assessment of the record current.
HASHED = {
    "questions": ("id", "statement", "source"),
    "answers": ("id", "statement", "package", "sources", "dependencies"),
    "relationships": ("id", "question_id", "answer_id", "type", "scope"),
    "formalizations": ("id", "target_type", "target_id", "package", "declarations", "toolchain", "dependencies"),
}


def load(root=ROOT):
    """Every record by collection and ID. A file holds one record and is named by its ID."""
    data = {}
    for directory in COLLECTIONS:
        rows = {}
        for path in sorted((root / directory).glob("*.json")):
            record = json.loads(path.read_text(encoding="utf-8"))
            if not isinstance(record, dict) or path.stem != record.get("id"):
                raise ValueError(f"{directory}/{path.name}: a file holds one record and is named <id>.json")
            rows[record["id"]] = record
        data[directory] = rows
    return data


def target_records(data, check, target_id):
    """The records an assessment of this type checks, each with its collection."""
    if check == "mathematical_review":
        return [("answers", data["answers"][target_id])]
    if check == "answer_fidelity":
        rel = data["relationships"][target_id]
        return [("relationships", rel), ("questions", data["questions"][rel["question_id"]]),
                ("answers", data["answers"][rel["answer_id"]])]
    f = data["formalizations"][target_id]
    collection = f["target_type"] + "s"
    return [("formalizations", f), (collection, data[collection][f["target_id"]])]


def fingerprint(data, check, target_id):
    bundle = [{k: record[k] for k in HASHED[collection] if k in record}
              for collection, record in target_records(data, check, target_id)]
    text = json.dumps(bundle, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(text.encode()).hexdigest()


def current(data, assessment):
    try:
        return assessment["revision"]["target_sha256"] == fingerprint(data, assessment["type"], assessment["target_id"])
    except KeyError:
        return False


def participants(data, check, target_id):
    """Everyone credited on the checked records for anything but curation."""
    return {c["contributor"] for _, record in target_records(data, check, target_id)
            for c in record.get("credits", []) if c["role"] != "curator"}


def independent(data, assessment):
    return assessment["verifier_id"] not in participants(data, assessment["type"], assessment["target_id"])


class Derived:
    """What the index computes once for the whole catalogue."""

    def __init__(self, data):
        self.data = data
        fidelity = defaultdict(list)
        for a in data["assessments"].values():
            if a["type"] == "answer_fidelity" and current(data, a):
                fidelity[a["target_id"]].append(a)
        self.check = {rid: self._level(fidelity[rid]) for rid in data["relationships"]}
        self.links = defaultdict(list)
        for rel in data["relationships"].values():
            self.links[rel["question_id"]].append(rel)

    def _level(self, found):
        if any(a["outcome"] == "substantive_discrepancy" for a in found):
            return "rejected"
        positive = [a for a in found if a["outcome"] in POSITIVE]
        if any(independent(self.data, a) for a in positive):
            return "independently_checked"
        return "checked" if positive else "unchecked"

    def counts(self, rel):
        """A relationship counts unless a check rejects it or its answer no longer stands."""
        return self.check[rel["id"]] != "rejected" and self.data["answers"][rel["answer_id"]]["standing"] == "current"

    def status(self, qid):
        counted = [r for r in self.links[qid] if self.counts(r)]
        resolutions = [self.data["answers"][r["answer_id"]]["publication"] for r in counted if r["type"] == "resolution"]
        if "published" in resolutions:
            return "solved"
        if resolutions:
            return "claimed"
        if any(r["type"] == "partial_answer" for r in counted):
            return "partial"
        return "open"
