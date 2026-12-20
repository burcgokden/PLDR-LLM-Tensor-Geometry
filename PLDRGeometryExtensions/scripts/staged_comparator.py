"""Compare a tracked project with its local dependency entirely inside the sandbox."""
import argparse
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib

EXT = "PLDRGeometryExtensions"
LOCAL = {"RecoveryRates", "PolarizationPrices", "IntegralRecovery", "CyclicObservability",
         "ResponseSpectrum"}
STAGES = ("resolve_dependencies", "build_challenge", "build_solution", "export_challenge",
          "export_solution", "compare_statements", "check_axioms")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def git(project, *args):
    return subprocess.check_output(["git", *args], cwd=project).decode().strip()


def read_json(path):
    def unique(pairs):
        require(len(pairs) == len(dict(pairs)), "Duplicate JSON key")
        return dict(pairs)
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def extract(project, tree, dest):
    path = f"{tree}:{EXT}/{project.name}"
    data = subprocess.check_output(["git", "archive", "--format=tar", path], cwd=project.parent.parent)
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for entry in archive:
            require(entry.isdir() or entry.isfile(), f"Unexpected object {entry.name}")
        archive.extractall(dest, filter="data")
    files = {}
    for item in dest.rglob("*"):
        if item.is_file():
            rel = item.relative_to(dest)
            blob = item.read_bytes()
            require(blob == (project / rel).read_bytes(), f"Dirty source {rel}")
            files[str(rel)] = hashlib.sha256(blob).hexdigest()
    require(files, "Empty archive")
    return files


def relocate(dest, local, evidence):
    for file, load, field, key in (("lakefile.toml", tomllib.loads, "require", "path"),
                                   ("lake-manifest.json", json.loads, "packages", "dir")):
        src = dest / file
        shutil.copyfile(src, evidence / ("original-" + file))
        text = src.read_text()
        original = load(text)
        paths = [x for x in original[field] if key in x or x.get("type") == "path"
                 or x["name"] == "PLGAShared"]
        require(len(paths) == int(local), f"Unexpected local dependencies in {file}")
        if local:
            dep, = paths
            require(dep["name"] == "PLGAShared" and dep[key] == "../Shared"
                    and text.count('"../Shared"') == 1, f"Wrong shared path in {file}")
            dep[key] = "Shared"
            src.write_text(text.replace('"../Shared"', '"Shared"'))
        require(load(src.read_text()) == original, f"Pin drift in {file}")
        shutil.copyfile(src, evidence / ("staged-" + file))


def stage(project, tree, dest, evidence):
    require(project.name in LOCAL | {"GramIdentifiability"} and project.parent.name == EXT,
            "Run in a supported extension")
    local = project.name in LOCAL
    inventory = {project.name: extract(project, tree, dest)}
    require(not (dest / "Shared").exists() and not (dest / ".lake").exists(),
            "Unexpected nested dependency or cache")
    (dest / ".lake").mkdir()
    if local:
        inventory["Shared"] = extract(project.parent / "Shared", tree, dest / "Shared")
        require(tomllib.loads((dest / "Shared/lakefile.toml").read_text())["name"] == "PLGAShared",
                "Missing shared package")
        (dest / ".lake/shared-build").mkdir()
        (dest / "Shared/.lake").symlink_to("../.lake/shared-build", target_is_directory=True)
    relocate(dest, local, evidence)
    shutil.copyfile(project / "comparator.json", evidence / "original.json")
    shutil.copyfile(dest / "comparator.json", evidence / "staged.json")
    (evidence / "sources.json").write_text(json.dumps(dict(tree=tree, files=inventory), indent=2)+"\n")


@contextlib.contextmanager
def dependencies(project, dest):
    source = project / ".lake/packages"
    target = dest / ".lake/packages"
    require(source.is_dir() and not source.is_symlink() and not target.exists(), "Missing local packages")
    try:
        source.rename(target)
        yield
    finally:
        if target.is_dir() and not source.exists():
            target.rename(source)
        require(source.is_dir(), "Package restoration failed")


def accepted(evidence):
    original = read_json(evidence / "original.json")
    effective = read_json(evidence / "effective.json")
    names = original["theorem_names"]
    require(names and len(names) == len(set(names)) and original == read_json(evidence / "staged.json"),
            "Invalid target inventory")
    submitted = dict(original)
    submitted.pop("enable_nanoda", None)
    kernels = effective["external_kernels"]
    require(set(kernels) == {"nanoda", "con-ron"} and effective == dict(submitted, external_kernels=kernels)
            and all(len(kernels[k]) == 1 and Path(kernels[k][0]).name == binary
                    for k, binary in [("nanoda", "nanoda_bin"), ("con-ron", "con-ron")]),
            "Changed comparison configuration")
    result = read_json(evidence / "result.json")
    report = result["report"]
    checks = report["kernel_reports"]
    require(result["sandboxed"] is True and result.get("version") and result["judgement"] == "accepted"
            and report["config"] == effective and set(checks) == {"Lean default", "nanoda", "con-ron"}
            and all(row["judgement"] == "success" for row in checks.values())
            and all(report[k]["judgement"] == "success" for k in STAGES),
            "Incomplete sandboxed comparison")
    print("Accepted", len(names), "targets with all three kernels")


def compare(project, dest, evidence, command):
    with dependencies(project, dest):
        with (evidence / "result.json").open("wb") as out, (evidence / "stderr.log").open("wb") as err:
            run = subprocess.run(command, cwd=dest, env=dict(os.environ, COMPARATOR_EVIDENCE=str(evidence)),
                                 stdout=out, stderr=err)
        (evidence / "exit.status").write_text(f"{run.returncode}\n")
        if run.returncode:
            sys.stderr.write((evidence / "stderr.log").read_text(errors="replace")[-4000:])
            raise SystemExit(run.returncode)
        accepted(evidence)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    evidence = parser.parse_args().evidence.resolve()
    evidence.mkdir(parents=True, exist_ok=False)
    project = Path.cwd()
    require(not git(project, "status", "--porcelain", "--untracked-files=no"), "Dirty checkout")
    commit = git(project, "rev-parse", "HEAD")
    tree = git(project, "rev-parse", "HEAD^{tree}")
    (evidence / "commit").write_text(commit+"\n")
    with tempfile.TemporaryDirectory(dir=project.parent) as tmp:
        dest = Path(tmp) / project.name
        stage(project, tree, dest, evidence)
        compare(project, dest, evidence, [project.parent / "scripts/verify-comparator.sh"])
