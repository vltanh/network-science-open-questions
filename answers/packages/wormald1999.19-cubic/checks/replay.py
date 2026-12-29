"""Compare fresh Challenge and Solution exports from a trusted project build."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re
import subprocess
import tempfile


def replay(project, scratch=None):
    def run(*cmd, **kwargs):
        return subprocess.run(cmd, cwd=project, check=True, **kwargs)

    comparators = sorted((project / "palomar").glob("*/comparator.json"))
    if not comparators:
        raise FileNotFoundError("No comparator configuration under lean/palomar/")
    run("lake", "env", "lean", "scripts/Audit.lean")
    prefix = Path(run("lean", "--print-prefix", capture_output=True, text=True).stdout.strip())
    checker = (prefix / "src/lean/lake/Lake/CLI/Check.lean").read_text()
    primitives = checker.split("def primitiveTargets", 1)[1].split("def builtinTargets", 1)[0]
    for source in comparators:
        print(f"Replaying {source.parent.name}", flush=True)
        config = json.loads(source.read_text())
        name = source.parent.name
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
        if scratch is None:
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
    parser.add_argument("--scratch", type=Path, help="Parent directory for temporary exports")
    args = parser.parse_args()
    replay(args.project.resolve(), args.scratch.resolve() if args.scratch else None)
