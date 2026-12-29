"""Check the graph specialization against both companion Lean builds."""

from argparse import ArgumentParser
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from replay import compare_exports


def main():
    checks = Path(__file__).resolve().parent
    default = checks.parents[1] / "kim2006.2-pointwise" / "lean"
    parser = ArgumentParser()
    parser.add_argument("--orders", type=Path, default=checks.parent / "lean")
    parser.add_argument("--tilt", type=Path, default=default)
    parser.add_argument("--replay", action="store_true",
                        help="Compare the joint theorem statements and replay their proofs.")
    parser.add_argument("--all", action="store_true",
                        help="Run finite checks, build both libraries and replay all comparisons.")
    args = parser.parse_args()
    orders = args.orders.resolve()
    tilt = args.tilt.resolve()
    if args.all:
        for package, project, tests in (
                (checks, orders, ("orders", "extremes")),
                (default.parent / "checks", tilt, ("orders", "critical"))):
            for test in tests:
                subprocess.run([sys.executable, "-B", str(package / f"{test}.py")], check=True)
            subprocess.run(["lake", "build"], cwd=project, check=True)
            subprocess.run([sys.executable, "-B", str(package / "replay.py"), str(project)],
                           check=True)
    source = checks / "Joint.lean"
    expected = set(re.findall(r"^#print axioms ([\w.]+)$", source.read_text(), re.M))
    if not expected:
        raise ValueError("Missing joint theorem audit")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(tilt / ".lake/build/lib/lean")
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
        cwd=orders, env=env, text=True, capture_output=True)
    print(result.stdout, end="")
    print(result.stderr, end="")
    result.check_returncode()
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    accepted = set()
    for name, axioms in re.findall(
            r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", result.stdout):
        extra = {a.strip() for a in axioms.split(",")} - allowed
        if extra:
            raise ValueError(f"Unexpected axioms in {name} {sorted(extra)}")
        accepted.add(name)
    if expected != accepted:
        raise ValueError(f"Missing axiom output for {sorted(expected - accepted)}")

    if args.replay or args.all:
        settings = json.loads((checks / "Joint/comparator.json").read_text())
        if not set(settings["theorem_names"]) <= accepted:
            raise ValueError("The axiom audit must include all joint comparison theorems")
        scratch = Path.home() / ".local/state/agent-scratch/RegularOrders"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as tmp:
            folder = Path(tmp)
            (folder / "Joint").mkdir()
            env["LEAN_PATH"] = os.pathsep.join((tmp, env["LEAN_PATH"]))
            for name in ("Joint/Challenge", "Joint"):
                src = checks / f"{name}.lean"
                out = folder / f"{name}.olean"
                subprocess.run(["lake", "env", "lean", f"--root={checks}", "-o", str(out),
                                str(src)], cwd=orders, env=env, check=True)
            compare_exports(orders, "RegularOrders", settings, env)


if __name__ == "__main__":
    main()
