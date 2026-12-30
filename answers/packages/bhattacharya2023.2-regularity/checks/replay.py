"""Compare fresh Challenge and Solution exports from a trusted project build."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib


def replay(project):
    name = tomllib.loads((project / "lakefile.toml").read_text())["name"]
    config = json.loads((project / "palomar" / name / "comparator.json").read_text())

    def definitions(path):
        begin = "-- BEGIN SHARED DEFINITIONS\n"
        end = "-- END SHARED DEFINITIONS\n"
        text = path.read_text()
        if text.count(begin) != 1 or text.count(end) != 1:
            raise ValueError(f"Missing shared definition block in {path}")
        return text.split(begin, 1)[1].split(end, 1)[0]

    challenge = project / "palomar" / name / "Challenge.lean"
    if definitions(challenge) != definitions(project / name / "Defs.lean"):
        raise ValueError("The shared definition blocks differ")
    subprocess.run(["lake", "env", "lean", "scripts/Audit.lean"], cwd=project, check=True)

    docs = Path(__file__).resolve().parents[1] / "docs"
    recorded = (docs / "paper_routes.tsv").read_text().splitlines()[1:]
    routes = (project / ".lake/route_deps.tsv").read_text().splitlines()
    declared = {l: set(deps[0].split(",")) if deps else set()
                for l, _, _, *deps in (row.split("\t") for row in recorded)}
    names = {name: label for _, name, label, _ in
             (row.split("\t") for row in routes)}
    audited = {label: {names[d] for d in deps.split(",") if d}
               for _, _, label, deps in (row.split("\t") for row in routes)}
    if declared != audited or len(declared) != len(routes):
        raise ValueError("The theorem dependency map differs from the Lean audit")
    entries = [row.split("\t") for row in routes]
    compared = [name + "Challenge." + row[1].rsplit(".", 1)[-1] for row in entries]
    if compared != config["theorem_names"]:
        raise ValueError("The audited declarations differ from the comparator list")
    paper = docs / "paper.tex"
    if paper.is_file():
        labels = set(re.findall(r"\\label\{([^}]+)\}", paper.read_text()))
        for row in entries:
            if row[2] and not set(row[2].split(",")) <= labels:
                raise ValueError(f"Missing manuscript reference for {row[1]}")
    compare_exports(project, name, config)


def compare_exports(project, name, config, env=None):
    """Replay the named declarations of both modules through the external kernels."""
    def run(*cmd, **kwargs):
        return subprocess.run(cmd, cwd=project, env=env, check=True, **kwargs)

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
