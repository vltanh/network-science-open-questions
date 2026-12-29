"""Check the graph specialization against both companion Lean builds."""

from argparse import ArgumentParser
import os
from pathlib import Path
import re
import subprocess


def main():
    checks = Path(__file__).resolve().parent
    default = checks.parents[1] / "kim2006.2-pointwise" / "lean"
    parser = ArgumentParser()
    parser.add_argument("--orders", type=Path, default=checks.parent / "lean")
    parser.add_argument("--tilt", type=Path, default=default)
    args = parser.parse_args()
    orders = args.orders.resolve()
    tilt = args.tilt.resolve()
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


if __name__ == "__main__":
    main()
