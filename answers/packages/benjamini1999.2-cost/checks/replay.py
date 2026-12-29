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
    begin = "-- BEGIN SHARED DEFINITIONS\n"
    end = "-- END SHARED DEFINITIONS\n"

    def definitions(path):
        raw = path.read_text()
        if raw.count(begin) != 1 or raw.count(end) != 1:
            raise ValueError(f"Expected the shared definition markers in {path}")
        return raw.split(begin, 1)[1].split(end, 1)[0]

    script = project / "palomar" / name / "Challenge.lean"
    parts = []
    for part in ("Defs", "TreeDefs", "FlagDefs", "BondDefs", "VDefs",
                 "VMarginalDefs", "CubicDefs", "AxisDefs"):
        source = (project / name / (part + ".lean")).read_text()
        start = "namespace " + name
        stop = "end " + name
        parts.append(source[source.index(start):source.rindex(stop) + len(stop)])
    if definitions(script) != "\n\n".join(parts) + "\n":
        raise ValueError("Challenge and library definitions differ")
    run("lake", "env", "lean", "scripts/Audit.lean")

    docs = Path(__file__).resolve().parents[1] / "docs"
    recorded = (docs / "paper_routes.tsv").read_text().splitlines()[1:]
    routes = (project / ".lake/route_deps.tsv").read_text().splitlines()
    if recorded != [line.rstrip() for line in routes]:
        raise ValueError("The formal dependency map does not match the Lean audit")
    papers = "\n".join((docs / p).read_text() for p in ("paper.tex", "virtual.tex"))
    labels = set(re.findall(r"\\label\{([^}]+)\}", papers))
    entries = [line.split("\t") for line in routes]
    targets = {name + "Challenge." + row[1].split(".")[-1] for row in entries}
    if targets != set(config["theorem_names"]):
        raise ValueError("The audited declarations and Comparator targets differ")
    if any(row[2] not in labels for row in entries):
        raise ValueError("Unrecognized paper label in the Lean audit")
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
