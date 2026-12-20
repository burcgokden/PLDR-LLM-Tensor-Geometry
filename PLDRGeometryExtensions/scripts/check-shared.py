"""Load both arithmetic libraries together after building Shared."""
from pathlib import Path
import subprocess
import argparse

from audit import parse
from replay import SHARED, expected, shared_modules, coverage

PAIR = ("RealCore.Square.AllPowers", "SliceCore.IntegralSolution")
NAMES = ("PLDR.Wires.ScalarExtension.all_powers", "IntegralSlices.integerAllPowers")


def run(modules, commands=""):
    source = "".join(f"import {m}\n" for m in modules) + commands
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                            text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("log", type=Path, help="Shared replay.log with its sibling replay.status")
    log = cli.parse_args().log
    wanted = expected(Path.cwd(), SHARED)
    coverage("Shared", wanted, shared_modules(log))
    for pair in (PAIR, ("RealCore.Square.Parameters", "SliceCore.Square.Parameters")):
        for order in (pair, pair[::-1]):
            run(order)
            print("Imported", *order, flush=True)
    print("Joint imports", len(wanted))
    checks = "".join(f"#check {name}\n" for name in NAMES)
    report = run(sorted(wanted), checks + "".join(f"#print axioms {n}\n" for n in NAMES))
    rows = [row for row in report.splitlines() if row.startswith("'")]
    if set(parse("\n".join(rows))) != set(NAMES):
        raise ValueError("Incomplete joint axiom reports")
