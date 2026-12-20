"""Build a raw Verso preview and check each output file against the 8 MiB limit."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

# Verso v4.37.0 matches the Lean toolchain used by all six projects.
REV = "df1f1b371ac1dddb9f817ac91e54f4745ab6e0df"
URL = "https://github.com/leanprover/verso.git"
LIMIT = 8 * 1024**2


def check_files(folder):
    if not (folder / "Challenge/index.html").is_file():
        raise ValueError("Missing Challenge/index.html")
    for path in sorted(folder.rglob("*")):
        if path.is_symlink():
            raise ValueError("Symlink in raw render")
        if path.is_file():
            size = path.stat().st_size
            print(path.relative_to(folder), size)
            if size > LIMIT:
                raise ValueError(f"{path.name} exceeds 8 MiB")


def render(root, work, verso):
    if not verso:
        verso = work / "vendor"
        subprocess.run(["git", "clone", "--no-checkout", URL, verso], check=True)
        subprocess.run(["git", "-C", verso, "checkout", "--detach", REV], check=True)
    if subprocess.check_output(["git", "-C", verso, "rev-parse", "HEAD"], text=True).strip() != REV:
        raise ValueError("Unexpected Verso revision")
    packages = work / ".lake/packages"
    packages.mkdir(parents=True)
    for name in ["Challenge.lean", "lean-toolchain", "lakefile.toml"]:
        shutil.copyfile(root / name, work / name)
    lakefile = work / "lakefile.toml"
    # Render the independent statement with its Git dependencies only.
    lakefile.write_text(lakefile.read_text().split("[[lean_lib]]")[0].split(
        '[[require]]\nname = "PLGAShared"')[0].replace(
        '["Challenge", "Solution"]', '["Challenge"]') +
        f'[[require]]\nname = "verso"\ngit = "{URL}"\nrev = "{REV}"\n\n'
        '[[lean_lib]]\nname = "Challenge"\nroots = ["Challenge"]\n')
    manifest = json.loads((root / "lake-manifest.json").read_text())
    deps = {p["name"]: p for p in manifest["packages"] if p["type"] == "git"}
    for p in json.loads((verso / "lake-manifest.json").read_text())["packages"]:
        if p["name"] in deps and deps[p["name"]]["rev"] != p["rev"]:
            raise ValueError("Conflicting dependency pins")
        deps.setdefault(p["name"], dict(p, inherited=True))
    deps["verso"] = dict(name="verso", url=URL, rev=REV, inputRev=REV, type="git", scope="",
                         inherited=False, manifestFile="lake-manifest.json",
                         configFile="lakefile.lean", subDir=None)
    for name in deps:
        for source in [root / ".lake/packages" / name, verso / ".lake/packages" / name, verso]:
            if (source.name == name or (name == "verso" and source == verso)) and source.is_dir():
                (packages / name).symlink_to(source.resolve(), target_is_directory=True)
                break
    manifest["packages"] = list(deps.values())
    (work / "lake-manifest.json").write_text(json.dumps(manifest))
    output = work / "raw"
    output.mkdir()
    subprocess.run(["lake", "build", "Challenge:literate"], cwd=work, check=True)
    subprocess.run(["lake", "exe", "verso-html", ".lake/build/literate", output], cwd=work, check=True)
    check_files(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verso", type=Path, help="Reusable local checkout of the pinned revision")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        render(Path.cwd(), Path(directory), args.verso)
