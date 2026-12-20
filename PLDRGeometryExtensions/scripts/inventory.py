"""Derive the published replay counts from project-qualified tracked modules."""
import argparse
from pathlib import Path
from replay import LOCAL, ROOT, SHARED, coverage, expected, shared_modules

EXT = Path(__file__).resolve().parents[1]


def inventory(logs=None):
    projects = sorted(p.parent for p in EXT.glob("*/comparator.json"))
    if len(projects) != 6:
        raise ValueError("Expected six project directories")
    scopes = [(p.name, p, LOCAL) for p in projects] + [
        ("Shared", EXT / "Shared", SHARED), ("manuscript", EXT.parent, ROOT)]
    qualified, counts = set(), {}
    for name, folder, libraries in scopes:
        modules = expected(folder, libraries)
        actual = shared_modules(logs / name / "replay.log") if logs else modules
        group = coverage(name, modules, actual)
        qualified.update(group)
        counts[name] = len(group)
        print(name, len(group))
    local = sum(counts[p.name] for p in projects)
    sentence = (f"{local} local, {counts['Shared']} shared and {counts['manuscript']} "
                f"manuscript modules ({len(qualified)} total)")
    if (EXT / "README.md").read_text().count(sentence) != 1:
        raise ValueError(f"Update the guide to report {sentence}")
    print("Matched", "replays and sources" if logs else "sources", sentence)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--logs", type=Path, help="Also require successful logs for all eight packages")
    inventory(cli.parse_args().logs)
