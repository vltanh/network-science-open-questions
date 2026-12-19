import json
import shutil
import tempfile
import unittest
from pathlib import Path

import format as formatter
from index import build_index
from model import ROOT, Derived, fingerprint, independent, load
from validate import problems

CURATOR = [{"contributor": "m", "role": "curator"}]
PAPERS = {"p2020": {"hub": "community-detection"}, "q2021": {"hub": "community-detection"}}


def catalogue():
    return {
        "questions": {"p2020.1": {"id": "p2020.1", "source": {"paper": "p2020", "location": "p. 1", "part": "open_problem", "quote": "…"},
                                  "statement": "Question", "kind": "theoretical", "related_questions": [], "credits": CURATOR}},
        "answers": {
            "d": {"id": "d", "title": "Draft", "statement": "Draft result", "publication": "draft", "standing": "current",
                  "sources": [{"citation": {"title": "A preprint", "url": "https://arxiv.org/abs/2601.00001"}}], "credits": [{"contributor": "ai", "role": "author"}, {"contributor": "m", "role": "director"}],
                  "attribution_note": "…", "dependencies": [], "references": []},
            "pub": {"id": "pub", "title": "Published", "statement": "Published result", "publication": "published", "standing": "current",
                    "sources": [{"paper": "q2021", "location": "Theorem 2"}], "credits": CURATOR,
                    "attribution_note": "…", "dependencies": [], "references": []},
        },
        "relationships": {},
        "formalizations": {},
        "assessments": {},
        "contributors": {"m": {"id": "m", "type": "human", "name": "Maintainer", "note": "…"},
                         "ai": {"id": "ai", "type": "ai", "name": "Agent", "note": "…"},
                         "r": {"id": "r", "type": "human", "name": "Reviewer", "note": "…"}},
    }


def link(d, answer, kind):
    rid = f"p2020.1--{answer}"
    d["relationships"][rid] = {"id": rid, "question_id": "p2020.1", "answer_id": answer, "type": kind, "scope": "…", "credits": [{"contributor": "m", "role": "claimant"}]}
    return rid


def check(d, rid, verifier, outcome):
    key = f"a{len(d['assessments'])}"
    d["assessments"][key] = {"id": key, "type": "answer_fidelity", "target_id": rid, "verifier_id": verifier,
                             "revision": {"target_sha256": fingerprint(d, "answer_fidelity", rid), "source_commit": "0" * 40},
                             "outcome": outcome, "date": "2026-12-01", "note": "…", "evidence": ["…"]}
    return d["assessments"][key]


class Status(unittest.TestCase):
    def test_links_count_unless_rejected(self):
        d = catalogue()
        self.assertEqual(Derived(d).status("p2020.1"), "open")
        partial = link(d, "d", "partial_answer")
        self.assertEqual(Derived(d).status("p2020.1"), "partial")
        link(d, "pub", "extension")
        self.assertEqual(Derived(d).status("p2020.1"), "partial")
        d["relationships"][partial]["type"] = "resolution"
        self.assertEqual(Derived(d).status("p2020.1"), "claimed")
        published = link(d, "pub", "resolution")
        self.assertEqual(Derived(d).status("p2020.1"), "solved")
        check(d, published, "r", "substantive_discrepancy")
        self.assertEqual(Derived(d).status("p2020.1"), "claimed")
        d["answers"]["d"]["standing"] = "withdrawn"
        self.assertEqual(Derived(d).status("p2020.1"), "open")

    def test_check_levels_and_independence(self):
        d = catalogue()
        rid = link(d, "d", "resolution")
        self.assertEqual(Derived(d).check[rid], "unchecked")
        self.assertFalse(independent(d, check(d, rid, "m", "passed")))
        self.assertEqual(Derived(d).check[rid], "checked")
        self.assertTrue(independent(d, check(d, rid, "r", "minor_discrepancy")))
        self.assertEqual(Derived(d).check[rid], "independently_checked")

    def test_display_text_leaves_checks_current(self):
        d = catalogue()
        rid = link(d, "d", "resolution")
        check(d, rid, "r", "passed")
        d["questions"]["p2020.1"]["known"] = "What is known now"
        d["answers"]["d"]["credits"].append({"contributor": "r", "role": "curator"})
        self.assertEqual(Derived(d).check[rid], "independently_checked")
        d["questions"]["p2020.1"]["statement"] = "Changed"
        self.assertEqual(Derived(d).check[rid], "unchecked")


class Index(unittest.TestCase):
    def test_papers_pose_and_answer(self):
        d = catalogue()
        link(d, "pub", "resolution")
        index = build_index(d, Derived(d))
        self.assertEqual(index["questions"]["p2020.1"]["status"], "solved")
        self.assertEqual(index["papers"]["p2020"]["poses"], ["p2020.1"])
        self.assertEqual(index["papers"]["q2021"]["answers"], [{"question": "p2020.1", "answer": "pub", "type": "resolution"}])


class Site(unittest.TestCase):
    def test_answers_carry_scope_credits_and_checks(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location("site_data", Path(__file__).with_name("site.py"))
        site = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(site)
        d = catalogue()
        rid = link(d, "d", "resolution")
        d["relationships"][rid]["scope"] = "Establishes the result for two balanced communities."
        check(d, rid, "r", "passed")
        prov = site.Provenance(d)
        entry = site.answer_entry(d["answers"]["d"], d["relationships"][rid], PAPERS, Derived(d), prov, [])
        self.assertEqual(entry["scope"], "Establishes the result for two balanced communities.")
        self.assertEqual(entry["credits"], [{"name": "Agent", "role": "by", "type": "ai"},
                                            {"name": "Maintainer", "role": "directed by", "type": "human"}])
        (fit,) = entry["stages"]["fit"]
        self.assertEqual((fit["outcome"], fit["by"], fit["type"], fit["independent"]), ("passed", "Reviewer", "human", True))
        self.assertNotIn("paper", entry["stages"])
        self.assertEqual(entry["check"], "independently_checked")


class Validate(unittest.TestCase):
    def test_references(self):
        d = catalogue()
        link(d, "d", "resolution")
        d["answers"]["d"]["sources"] = [{"paper": "unlisted"}]
        check(d, "p2020.1--d", "ai", "failed")
        found = problems(d, PAPERS)
        self.assertTrue(any("paper unlisted" in p for p in found))
        self.assertTrue(any("does not fit answer_fidelity" in p for p in found))
        self.assertFalse(problems(catalogue(), PAPERS))


class Format(unittest.TestCase):
    def test_one_record_per_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(ROOT / "schemas", root / "schemas")
            d = catalogue()
            rid = link(d, "d", "resolution")
            for directory in ("questions", "answers", "relationships", "formalizations", "assessments", "contributors"):
                (root / directory).mkdir()
            (root / "answers" / "bundle.json").write_text(json.dumps(list(d["answers"].values())))
            (root / "relationships" / "x.json").write_text(json.dumps({**d["relationships"][rid], "id": "x"}))
            formatter.main(root)
            self.assertEqual(sorted(p.name for p in (root / "answers").iterdir()), ["d.json", "pub.json"])
            self.assertEqual([p.name for p in (root / "relationships").iterdir()], [f"{rid}.json"])
            self.assertEqual(load(root)["answers"]["pub"], d["answers"]["pub"])


if __name__ == "__main__":
    unittest.main()
