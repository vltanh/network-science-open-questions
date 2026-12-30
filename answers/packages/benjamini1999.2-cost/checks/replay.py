"""Compare fresh Challenge and Solution exports from a trusted project build."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

from challenge import check


def check_routes(docs, entries):
    """Compare the proof graphs after identifying statements with a shared label."""
    def rows(name):
        for line in (docs / name).read_text().splitlines():
            if line and not line.startswith("#"):
                yield line.split("\t")

    def reachable(graph, label):
        pending = list(graph[label])
        seen = set()
        while pending:
            node = pending.pop()
            if node not in seen:
                seen.add(node)
                pending.extend(graph[node])
        return seen

    labels = {row[1]: row[2] for row in entries}
    formal = {label: set() for label in labels.values()}
    for _, _, label, uses in entries:
        formal[label].update(labels[d] for d in uses.split(",") if d and labels[d] != label)
    article = {}
    for label, _, proved, *deps in rows("paper_routes.tsv"):
        if proved != "1" or label in article:
            raise ValueError(f"Missing or duplicate proof for {label}")
        article[label] = set(deps[0].split(",")) if deps else set()
    if article.keys() != formal.keys():
        raise ValueError("The proof graphs refer to different statements")

    delta = set()
    for label in article:
        for sign, source, target in [("-", article, formal), ("+", formal, article)]:
            for dep in source[label] - reachable(target, label):
                delta.add((label, sign + dep))
    documented = {(label, dep) for label, dep, reason in rows("route_differences.tsv") if reason.strip()}
    if documented != delta:
        raise ValueError(f"Unmatched proof dependencies: {documented ^ delta}")


def replay(project):
    def run(*cmd, **kwargs):
        return subprocess.run(cmd, cwd=project, check=True, **kwargs)

    name = tomllib.loads((project / "lakefile.toml").read_text())["name"]
    config = json.loads((project / "palomar" / name / "comparator.json").read_text())
    check(project)
    run("lake", "env", "lean", "scripts/Audit.lean")
    docs = Path(__file__).resolve().parents[1] / "docs"
    recorded = (docs / "lean_routes.tsv").read_text().splitlines()[1:]
    routes = (project / ".lake/route_deps.tsv").read_text().splitlines()
    if recorded != [line.rstrip() for line in routes]:
        raise ValueError("The formal dependency map does not match the Lean audit")
    paper = (docs / "paper.tex").read_text()
    labels = set(re.findall(r"\\label\{([^}]+)\}", paper))
    entries = [line.split("\t") for line in routes]
    targets = {name + "Challenge." + row[1].split(".")[-1] for row in entries}
    if targets != set(config["theorem_names"]):
        raise ValueError("The audited declarations and comparator targets differ")
    if any(row[2] not in labels for row in entries):
        raise ValueError("Unrecognized paper label in the Lean audit")
    check_routes(docs, entries)
    prefix = Path(run("lean", "--print-prefix", capture_output=True, text=True).stdout.strip())
    checker = (prefix / "src/lean/lake/Lake/CLI/Check.lean").read_text()
    primitives = checker.split("def primitiveTargets", 1)[1].split("def builtinTargets", 1)[0]
    names = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
    names.extend(config["theorem_names"])
    names.extend(config["permitted_axioms"])
    names.extend(re.findall(r"\x60\x60([\w.]+)", re.sub(r"--[^\n]*", "", primitives)))
    names.extend(config["definition_names"])
    config.pop("enable_nanoda")
    config["external_kernels"] = {
        "nanoda": [str(prefix / "bin/nanoda_bin")],
        "con-ron": [str(prefix / "bin/con-ron"), "--verified", "--jobs=2"],
    }
    scratch = Path.home() / ".local/state/agent-scratch" / name
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        folder = Path(tmp)
        settings = folder / "replay.json"
        settings.write_text(json.dumps(config))
        options = [f"--config={settings}"]
        for role in ("challenge", "solution"):
            path = folder / role
            with path.open("xb") as out:
                run("lake", "env", "leanexport", config[role + "_module"], "--", *names, stdout=out)
            options.append(f"--{role}-from-export={path}")
        run("lake", "env", "lake", "comparator", *options)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("project", type=Path, nargs="?",
                        default=Path(__file__).resolve().parents[1] / "lean")
    replay(parser.parse_args().project.resolve())
