"""Replay the graph statements with the pinned order and tilt libraries."""

from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from replay import compare_exports


def verify_library(project, name, digest):
    h = sha256()
    for source in sorted((project / name).rglob("*.lean")):
        h.update(source.relative_to(project).as_posix().encode() + b"\0")
        h.update(sha256(source.read_bytes()).digest())
    if h.hexdigest() != digest:
        raise ValueError(f"Unexpected {name} source digest {h.hexdigest()}")


def main():
    checks = Path(__file__).resolve().parent
    packages = checks.parents[1]
    orders = packages / "steger1999.5-dense"
    tilt = packages / "kim2006.2-pointwise"
    parser = ArgumentParser()
    parser.add_argument("--orders", type=Path, default=orders / "lean")
    parser.add_argument("--tilt", type=Path, default=tilt / "lean")
    parser.add_argument("--packing", type=Path, default=checks.parent / "lean")
    parser.add_argument("--joint", type=Path, default=orders / "checks/Joint.lean")
    args = parser.parse_args()
    graph, rank, core = (p.resolve() for p in (args.orders, args.tilt, args.packing))
    joint = args.joint.resolve()
    verify_library(graph, "EdgeOrders",
                   "a875e5ec40e15b01620b77528b58a9402cd230ceb279dc01f3af7f22822a7026")
    verify_library(rank, "RankTilt",
                   "2c91bff8d4f12dc6d27c67420631880668a7054b5340ecd86b8bbed050d7504f")
    if sha256(joint.read_bytes()).hexdigest() != (
            "619102a42165cf8a65ebc04f6bb366ff4d38fc6c09dfe035eea6749f6eef52ca"):
        raise ValueError("Unexpected Joint.lean")
    for project, module in [(graph, "EdgeOrders"), (rank, "RankTilt"), (core, "CliquePacking")]:
        subprocess.run(["lake", "build", module], cwd=project, check=True)
    settings = json.loads((checks / "Pack/comparator.json").read_text())
    scratch = Path.home() / ".local/state/agent-scratch/CliqueOrders"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        folder = Path(tmp)
        (folder / "Pack").mkdir()
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([tmp, *(str(p / ".lake/build/lib/lean")
                                                  for p in (rank, core))])
        for root, name in ((joint.parent, "Joint"), (checks, "Pack/Challenge"), (checks, "Pack")):
            cmd = ["lake", "env", "lean", f"--root={root}", "-o", str(folder / f"{name}.olean")]
            if name != "Pack/Challenge":
                cmd.append("-DwarningAsError=true")
            result = subprocess.run(cmd + [str(root / f"{name}.lean")], cwd=graph,
                                    env=env, text=True, capture_output=True)
            if result.returncode or name == "Pack":
                print(result.stdout, result.stderr)
            result.check_returncode()
        axioms = dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", result.stdout))
        for theorem in settings["theorem_names"]:
            if set(axioms[theorem].split(", ")) - set(settings["permitted_axioms"]):
                raise ValueError(f"Unexpected axiom in {theorem}")
        compare_exports(graph, "CliqueOrders", settings, env)


if __name__ == "__main__":
    main()
