"""Compare fresh Challenge and Solution exports from a trusted project build."""

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from challenge import check, targets


def replay(project, target):
    def run(*cmd, **kwargs):
        return subprocess.run(cmd, cwd=project, check=True, **kwargs)

    name = target.name
    check(project, target)
    config = json.loads((target / "comparator.json").read_text())
    print("Kernel replay for", name, flush=True)
    prefix = Path(
        run("lean", "--print-prefix", capture_output=True, text=True).stdout.strip()
    )
    checker = (prefix / "src/lean/lake/Lake/CLI/Check.lean").read_text()
    primitives = checker.split("def primitiveTargets", 1)[1].split(
        "def builtinTargets", 1
    )[0]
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
    scratch = Path(
        os.getenv("MAYER_SCRATCH", Path.home() / ".local/state/agent-scratch" / name)
    )
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        folder = Path(tmp)
        settings = folder / "replay.json"
        settings.write_text(json.dumps(config))
        options = [f"--config={settings}"]
        for role in ("challenge", "solution"):
            path = folder / role
            with path.open("xb") as out:
                run(
                    "lake",
                    "env",
                    "leanexport",
                    config[role + "_module"],
                    "--",
                    *names,
                    stdout=out,
                )
            options.append(f"--{role}-from-export={path}")
        run("lake", "env", "lake", "comparator", *options)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1] / "lean"
    subprocess.run(["lake", "env", "lean", "scripts/Audit.lean"], cwd=root, check=True)
    for item in targets(root):
        replay(root, item)
