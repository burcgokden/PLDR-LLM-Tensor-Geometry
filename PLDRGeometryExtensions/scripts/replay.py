"""Replay tracked Lean modules and match selected owners to the two replay logs."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import resource
import sys
import time

from audit import parse

SHARED = ("RealCore", "SliceCore", "SpectralCore")
LOCAL = ("Proofs", "Solution")
ROOT = ("PLDRGeometry",)


def expected(folder, libraries):
    files = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"], cwd=folder)
    modules = [path[:-5].replace("/", ".") for path in files.decode().split("\0") if path]
    result = [m for m in modules if m.split(".")[0] in libraries]
    if {m.split(".")[0] for m in result} != set(libraries) or len(set(result)) != len(result):
        raise ValueError(f"Incomplete source inventory in {folder}")
    return set(result)


def coverage(project, wanted, modules, owners=None):
    counts = Counter(modules)
    errors = {m for m in wanted | set(counts) if counts[m] != 1 or m not in wanted}
    if errors:
        affected = sorted(n for n, m in (owners or {}).items() if m in errors)
        raise ValueError(f"{project} replay mismatch {sorted(errors)}, affected targets {affected}")
    return {(project, m) for m in wanted}


def replayed(log):
    modules = []
    for line in log.splitlines():
        row = re.fullmatch(r"replaying ([\w.']+)", line)
        if not row:
            raise ValueError(f"Malformed replay row {line!r}")
        modules.append(row[1])
    return modules


def join(project, local, shared, owners, report):
    parse(report, owners)
    for name, module in owners.items():
        source = "Shared" if module.split(".")[0] in SHARED else project
        if (source, module) not in local | shared:
            raise ValueError(f"Missing owner for {name} in {source}/{module}")


def run(folder, libraries, output):
    output.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    result = subprocess.run(["lake", "env", "leanchecker", "-v", *libraries], cwd=folder,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "replay.log").write_bytes(result.stdout)
    (output / "replay.status").write_text(f"{result.returncode}\n")
    # Linux reports the largest child RSS in KiB. Keep the module stream exact.
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    stats = {"libraries": list(libraries), "exit": result.returncode,
             "seconds": round(time.monotonic() - start, 3),
             "threads": os.getenv("LEAN_NUM_THREADS", "default"),
             "peak_child_bytes": peak if sys.platform == "darwin" else 1024 * peak}
    (output / "replay.json").write_text(json.dumps(stats, indent=2) + "\n")
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as stream:
            print("### Lean replay\n", json.dumps(stats), file=stream)
    print(json.dumps(stats))
    print(result.stdout.decode(), end="")
    print(f"{folder.name} replay exit {result.returncode}")
    result.check_returncode()
    return replayed(result.stdout.decode())


def shared_modules(path):
    if path.with_suffix(".status").read_text() != "0\n":
        raise ValueError("Shared replay failed")
    return replayed(path.read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("manuscript", "shared", "project"))
    parser.add_argument("output", type=Path)
    parser.add_argument("--shared-log", type=Path)
    args = parser.parse_args()
    folder = Path.cwd()
    libraries = {"project": LOCAL, "shared": SHARED, "manuscript": ROOT}[args.kind]
    modules = run(folder, libraries, args.output)
    owners = {}
    if args.kind == "project":
        from metadata import validate
        owners = validate(folder)
    local = coverage(folder.name, expected(folder, libraries), modules, owners)
    if args.kind == "shared" and "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
            print("modules=" + json.dumps(sorted(modules)), file=stream)
    if args.kind == "project":
        if args.shared_log:
            previous = shared_modules(args.shared_log)
        else:
            previous = json.loads(os.environ["SHARED_REPLAY"])
        shared = coverage("Shared", expected(folder.parent / "Shared", SHARED), previous, owners)
        join(folder.name, local, shared, owners, (args.output / "owners.log").read_text())
        print(f"Verified replay of all {len(owners)} selected owners")
    from all_theorems import audit_modules
    audit_modules(folder, set(modules), args.output)
    print(f"Checked {len(local)} modules in {folder.name}")


if __name__ == "__main__":
    main()
