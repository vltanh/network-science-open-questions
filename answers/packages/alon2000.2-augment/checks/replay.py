"""Compare fresh Challenge and Solution exports from a trusted project build."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib


def replay(project):
    def run(*cmd, **kwargs):
        return subprocess.run(cmd, cwd=project, check=True, **kwargs)

    name = tomllib.loads((project / "lakefile.toml").read_text())["name"]
    config = json.loads((project / "palomar" / name / "comparator.json").read_text())
    def definitions(path):
        return path.read_text().split("-- BEGIN SHARED DEFINITIONS")[1].split(
            "-- END SHARED DEFINITIONS")[0]

    if definitions(project / "palomar" / name / "Challenge.lean") != definitions(
            project / name / "Defs.lean"):
        raise ValueError("Challenge and library definitions differ")
    run("lake", "env", "lean", "scripts/Audit.lean")
    rows = (project / ".lake/route_deps.tsv").read_text().splitlines()
    labels = {row.split("\t")[1]: row.split("\t")[2] for row in rows}
    routes = {}
    for row in rows:
        _, theorem, label, deps = row.split("\t")
        routes[label] = {labels[d] for d in deps.split(",") if d}
    article = {}
    for row in (Path(__file__).resolve().parents[1] / "docs/paper_routes.tsv").read_text().splitlines()[1:]:
        parts = row.split("\t")
        article[parts[0]] = set(parts[3].split(",")) if len(parts) > 3 and parts[3] else set()
    if routes != article:
        raise ValueError("Proof dependencies differ from the manuscript")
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
