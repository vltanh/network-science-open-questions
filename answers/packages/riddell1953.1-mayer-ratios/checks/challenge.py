"""Compare the shared mathematical definitions and the public statement headers."""

import json
import re
import sys
import tomllib
from pathlib import Path


def shared(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1
    )[0]


def headers(text):
    return re.findall(r"^theorem (\w+)([\s\S]*?) := by\b", text, re.M)


def targets(project):
    lake = tomllib.loads((project / "lakefile.toml").read_text())
    library = next(lib for lib in lake["lean_lib"] if lib["name"] == "Palomar")
    roots = library["roots"]
    modules = [name.split(".")[0] for name in roots if name.endswith(".Challenge")]
    pairs = [name + "." + r for name in modules for r in ("Challenge", "Solution")]
    if not modules or roots != pairs or len(roots) != len(set(roots)):
        raise ValueError("Expected paired comparator modules in the Lake library")
    for name in modules:
        yield project / library["srcDir"] / name


def check(project, folder):
    challenge = (folder / "Challenge.lean").read_text()
    solution = (folder / "Solution.lean").read_text()
    source = project / "MayerRatios"
    definitions = "\n".join(
        (source / name).read_text() for name in ("GasDefs.lean", "GapModels.lean", "Canonical.lean")
    )
    cursor = 0
    for block in shared(challenge).strip().split("\n\n"):
        start = definitions.find(block + "\n", cursor)
        if start < 0:
            raise ValueError(f"Definition mismatch in {folder.name} at {block[:80]}")
        cursor = start + len(block)
    cfg = json.loads((folder / "comparator.json").read_text())
    for role in ("challenge", "solution"):
        if cfg[role + "_module"] != folder.name + "." + role.title():
            raise ValueError("Comparator module differs")
    if headers(challenge) != headers(solution):
        raise ValueError("Statement headers differ")
    names = [folder.name + "Challenge." + name for name, _ in headers(solution)]
    if names != cfg["theorem_names"] or len(set(names)) != len(names):
        raise ValueError("Comparator target list differs")
    if ".Challenge" in solution or "sorry" in solution:
        raise ValueError("Check Solution imports and proofs")
    if challenge.count("by sorry") != len(names):
        raise ValueError("Check Challenge placeholders")
    print(folder.name, "Shared definitions, statement headers and comparator targets agree.")


if __name__ == "__main__":
    default = Path(__file__).resolve().parents[1] / "lean"
    root = Path(sys.argv[1]) if sys.argv[1:] else default
    for item in targets(root):
        check(root, item)
