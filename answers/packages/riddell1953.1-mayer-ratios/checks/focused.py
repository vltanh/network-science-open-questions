"""Reconstruct and compare the Lean archives from the package sources."""

import io
import json
import re
import zipfile
from hashlib import sha256
from pathlib import Path

from challenge import check, targets

PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE / "lean"


def project():
    paths = [ROOT / name for name in ("LICENSE", "lakefile.toml", "lake-manifest.json", "lean-toolchain")]
    paths += list((ROOT / "MayerRatios").glob("*.lean"))
    paths += list((ROOT / "scripts").glob("*.lean"))
    for directory in targets(ROOT):
        check(ROOT, directory)
        paths += [directory / name for name in (
            "Challenge.lean", "Solution.lean", "formalization.yaml", "comparator.json"
        )]
    if any(p.is_symlink() or not p.is_file() for p in paths):
        raise ValueError("Expected ordinary project source files")
    return {str(p.relative_to(ROOT)): p.read_bytes() for p in sorted(paths)}


def imports(text):
    for module in re.findall(r"^(?:public )?import (?:all )?(MayerRatios\.\w+)", text, re.M):
        yield module.replace(".", "/") + ".lean"


def article(src, name):
    prefix = f"palomar/{name}/"
    parts = {
        path: data for path, data in src.items()
        if path.startswith(prefix) or "/" not in path
    }
    stack = list(imports(parts[prefix + "Solution.lean"].decode()))
    while stack:
        path = stack.pop()
        if path not in parts:
            parts[path] = src[path]
            stack.extend(imports(src[path].decode()))
    lake = src["lakefile.toml"].decode()
    pair = f'roots = ["{name}.Challenge", "{name}.Solution"]'
    lake, matches = re.subn(r"(?ms)^roots = \[.*?\]", pair, lake)
    if matches != 1:
        raise ValueError("Expected one set of Palomar roots")
    parts["lakefile.toml"] = lake.encode()
    cfg = json.loads(parts[prefix + "comparator.json"])
    modules = sorted(p[:-5].replace("/", ".") for p in parts if p.startswith("MayerRatios/"))
    modules.append(cfg["solution_module"])
    text = src["scripts/Audit.lean"].decode()
    body = text[:text.index("import all")]
    body += "".join(f"import all {m}\n" for m in modules)
    body += "\n" + text[text.index("open Lean"):text.index("    `MayerRatiosChallenge.")]
    body += ",\n".join("    `" + t for t in cfg["theorem_names"]) + "]\n"
    body += text[text.index("  let allowed :"):]
    parts["scripts/Audit.lean"] = body.encode()
    return dict(sorted(parts.items()))


def bundle(files):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w") as archive:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return buf.getvalue()


def archives():
    src = project()
    yield PACKAGE / "submission.zip", src
    for directory in targets(ROOT):
        name = directory.name
        path = PACKAGE / "docs"
        if name != "MayerRatios":
            path /= name
        yield path / "formalization.zip", article(src, name)


def compare(archive, src):
    expected = sha256(archive.read_bytes()).hexdigest() + "  " + archive.name + "\n"
    if archive.with_suffix(".zip.sha256").read_text() != expected:
        raise ValueError(f"Digest mismatch for {archive.name}")
    with zipfile.ZipFile(archive) as z:
        if z.namelist() != sorted(src) or any(z.read(p) != b for p, b in src.items()):
            raise ValueError(f"Source mismatch for {archive.name}")
    print(archive.relative_to(PACKAGE), "archive and declared source files agree.")


if __name__ == "__main__":
    for archive, src in archives():
        compare(archive, src)
