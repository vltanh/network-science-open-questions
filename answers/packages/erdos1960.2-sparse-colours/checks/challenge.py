"""Compare the self-contained statement with the modular definitions and theorem headers."""

from argparse import ArgumentParser
from difflib import unified_diff
import json
from pathlib import Path
import re

ROOTS = (
    "Paths", "DifferenceDefs", "SlopeChordDefs", "VectorSharpDefs", "EarlyDefs",
    "ProfileDefs", "SurplusDefs", "DeviationDefs", "SamplingDefs", "FixedBlockDefs",
)


def definitions(project):
    """Expand local imports in dependency order and close each file's open sections."""
    modules = set()
    imports = {}
    bodies = []

    def visit(name):
        if name in modules:
            return
        modules.add(name)
        path = project / "SparseColours" / (name + ".lean")
        source = path.read_text(encoding="utf-8").strip()
        header, body = source.split("@[expose] public section", 1)
        for line in header.splitlines():
            if line.startswith("public import SparseColours."):
                visit(line.removeprefix("public import SparseColours."))
            elif line.startswith("public import Mathlib."):
                imports[line] = None
            elif line and line != "module" and not (line.startswith("/-! ") and line.endswith(" -/")):
                raise ValueError(f"Unrecognised header in {path}: {line}")
        block = source.rsplit("public import ", 1)[1].split("\n", 1)[1].strip()
        if body.count("noncomputable section") != 1 or not body.endswith(
            ("end SparseColours", "end SparseColours.Fixed")
        ):
            raise ValueError(f"Unexpected section structure in {path}")
        if "\nend\n" not in block:
            block += "\n\nend"
        bodies.append(block + "\nend")

    for name in ROOTS:
        visit(name)
    return "module\n\n" + "\n".join(imports) + "\n\n" + "\n\n".join(bodies) + "\n"


def check(project):
    folder = project / "palomar" / "SparseColours"
    config = json.loads((folder / "comparator.json").read_bytes())
    challenge = (folder / "Challenge.lean").read_text(encoding="utf-8")
    solution = (folder / "Solution.lean").read_text(encoding="utf-8")
    contents, statements = challenge.split("\npublic section\n\nopen SparseColours\n")
    expected = definitions(project)
    if contents != expected:
        raise ValueError("".join(unified_diff(
            contents.splitlines(True), expected.splitlines(True), "Challenge", "Definitions"
        )))
    targets = []
    templates = re.split("^theorem ", statements, flags=re.M)[1:]
    proofs = re.split("^theorem ", solution, flags=re.M)[1:]
    for template, proof in zip(templates, proofs, strict=True):
        name = template.split()[0]
        targets.append("SparseColoursChallenge." + name)
        header, _ = template.split("by sorry", 1)
        if not header.rstrip().endswith(":=") or not " ".join(proof.split()).startswith(
            " ".join(header.split()) + " "
        ):
            raise ValueError(f"Statement mismatch at {name}")
    if sorted(targets) != sorted(config["theorem_names"]) or not targets:
        raise ValueError("The declarations differ from the comparator targets")
    print("The Challenge definitions, theorem headers and comparator targets agree.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("project", type=Path, nargs="?",
                        default=Path(__file__).resolve().parents[1] / "lean")
    check(parser.parse_args().project)
