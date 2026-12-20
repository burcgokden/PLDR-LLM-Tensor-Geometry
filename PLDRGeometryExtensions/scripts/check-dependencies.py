"""Check the eight Lake manifests and the shared dependency paths against the root pins."""
from pathlib import Path
import re
import tomllib

from staged_comparator import LOCAL, read_json, require

ext = Path(__file__).resolve().parent.parent
root = ext.parent
projects = [root, ext / "Shared", ext / "GramIdentifiability", *(ext / p for p in sorted(LOCAL))]
reference = None
for project in projects:
    manifest = read_json(project / "lake-manifest.json")
    lake = tomllib.loads((project / "lakefile.toml").read_text())
    require(manifest["name"] == lake["name"] and manifest["packagesDir"] == ".lake/packages",
            f"Package name or cache path changed in {project}")
    require((project / "lean-toolchain").read_bytes() == (root / "lean-toolchain").read_bytes(),
            "Toolchain mismatch")
    packages = manifest["packages"]
    sources = [p for p in packages if p["type"] == "git"]
    pins = {p["name"]: p for p in sources}
    if reference is None:
        reference = pins
    require(len(pins) == len(sources) == 9 and pins == reference and all(
        re.fullmatch("[0-9a-f]{40}", p["rev"]) and p["url"].startswith("https://github.com/")
        and p["subDir"] is None and p["configFile"] in ("lakefile.lean", "lakefile.toml")
        for p in pins.values()), f"Git dependency mismatch in {project}")
    local = [p for p in packages if p["type"] != "git"]
    expected = [{"name": "mathlib", "git": pins["mathlib"]["url"], "rev": "v4.37.0"}]
    if project.name in LOCAL:
        expected.append({"name": "PLGAShared", "path": "../Shared"})
        dep, = local
        require(dep["type"] == "path" and dep["name"] == "PLGAShared" and dep["dir"] == "../Shared"
                and dep["configFile"] == "lakefile.toml" and dep["manifestFile"] == "lake-manifest.json"
                and (project / dep["dir"]).resolve(strict=True) == ext / "Shared", f"Wrong path in {project}")
    else:
        require(not local, f"Unexpected local dependency in {project}")
    require(lake["require"] == expected, f"Unexpected Lake requirements in {project}")
    print(project.relative_to(root), len(sources), "Git pins,", len(local), "local")
