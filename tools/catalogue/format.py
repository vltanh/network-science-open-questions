#!/usr/bin/env python3
"""Rewrite the records in canonical form.

    python tools/catalogue/format.py

Records may arrive one to a file or as arrays, under any file name. Each is written to
<collection>/<id>.json, its keys in the order of its schema, and the files they came from are removed.
A relationship's ID is set to <question>--<answer>.
"""
import json
import sys

from model import COLLECTIONS, ROOT


def canonical(record, schema):
    order = list(schema["properties"])
    return {k: record[k] for k in sorted(record, key=lambda k: order.index(k) if k in order else len(order))}


def main(root=ROOT):
    plan = {}
    for directory, kind in COLLECTIONS.items():
        schema = json.loads((root / "schemas" / f"{kind}.schema.json").read_text(encoding="utf-8"))
        records, sources = {}, []
        for path in sorted((root / directory).glob("*.json")):
            raw = json.loads(path.read_text(encoding="utf-8"))
            sources.append(path)
            for record in raw if isinstance(raw, list) else [raw]:
                if directory == "relationships":
                    record["id"] = f"{record['question_id']}--{record['answer_id']}"
                if record["id"] in records and records[record["id"]] != record:
                    sys.exit(f"{directory}: two different records have the ID {record['id']}; nothing was written")
                records[record["id"]] = canonical(record, schema)
        plan[directory] = (records, sources)
    changed = 0
    for directory, (records, sources) in plan.items():
        targets = {root / directory / f"{rid}.json" for rid in records}
        for rid, record in records.items():
            path = root / directory / f"{rid}.json"
            text = json.dumps(record, indent=2, ensure_ascii=False) + "\n"
            if not path.exists() or path.read_text(encoding="utf-8") != text:
                path.write_text(text, encoding="utf-8")
                changed += 1
        for path in sources:
            if path not in targets:
                path.unlink()
                changed += 1
    print("files written or removed:", changed)


if __name__ == "__main__":
    main()
