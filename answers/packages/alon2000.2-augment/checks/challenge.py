"""Compare the shared mathematical definitions and the public statement headers."""

import json
import re
import sys
from pathlib import Path


def shared(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1
    )[0]


def headers(text):
    return re.findall(r"^theorem (\w+)([\s\S]*?) := by\b", text, re.M)


def check(project):
    folder = project / "palomar/DiameterThree"
    challenge = (folder / "Challenge.lean").read_text()
    solution = (folder / "Solution.lean").read_text()
    definitions = (project / "DiameterThree/Defs.lean").read_text()
    cfg = json.loads((folder / "comparator.json").read_text())
    if shared(challenge) != shared(definitions):
        raise ValueError("Mathematical definitions differ")
    if headers(challenge) != headers(solution):
        raise ValueError("Statement headers differ")
    names = ["DiameterThreeChallenge." + name for name, _ in headers(solution)]
    if names != cfg["theorem_names"] or len(set(names)) != len(names):
        raise ValueError("Comparator target list differs")
    if "DiameterThree.Challenge" in solution or "sorry" in solution:
        raise ValueError("Check Solution imports and proofs")
    if challenge.count("by sorry") != len(names):
        raise ValueError("Check Challenge placeholders")
    print("Shared definitions, statement headers and comparator targets agree.")


if __name__ == "__main__":
    default = Path(__file__).resolve().parents[1] / "lean"
    check(Path(sys.argv[1]) if sys.argv[1:] else default)
