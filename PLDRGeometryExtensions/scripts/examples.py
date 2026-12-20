"""Check the complete example inventory before running any of it."""
from pathlib import Path
import runpy

EXPECTED = {
    "IntegralRecovery": {"distortion.py", "integer.py", "zero_loss.py"},
    "RecoveryRates": {"rates.py", "separation.py"},
    "CyclicObservability": {"observability.py"},
    "PolarizationPrices": {"prices.py", "recovery.py"},
    "GramIdentifiability": {"identifiability.py", "stability.py"},
    "ResponseSpectrum": {"compression.py", "selection.py"},
}


def inventory(project):
    if project.name not in EXPECTED:
        raise ValueError(f"Unknown project {project.name}")
    folder = project / "examples"
    expected = EXPECTED[project.name]
    found = {p.relative_to(folder).as_posix() for p in folder.rglob("*.py")}
    if found != expected:
        raise ValueError(f"{project.name}/examples missing {sorted(expected-found)}, "
                         f"unexpected {sorted(found-expected)}")
    paths = [folder / name for name in sorted(expected)]
    for path in paths:
        if not path.is_file() or path.is_symlink():
            raise ValueError(f"Expected a regular example file at {path}")
    return paths


def main():
    project = Path.cwd()
    try:
        paths = inventory(project)
    except ValueError as error:
        raise SystemExit(str(error)) from error
    for path in paths:
        print(path.relative_to(project), flush=True)
        runpy.run_path(str(path), run_name="__main__")


if __name__ == "__main__":
    main()
