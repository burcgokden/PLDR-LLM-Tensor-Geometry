#!/usr/bin/env python3
"""Check theorem ownership in the compiled environment and all transitive axioms."""
import json
from audit import parse as audit
import subprocess
from metadata import ROOT, validate


def inspect(owners, root=ROOT):
    source = """import Solution
open Lean in
run_cmd do
  let env ← getEnv
  for s in NAMES do
    let n := s.toName
    let some (.thmInfo _) := env.find? n | throwError "Expected a theorem {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No defining module for {n}"
    IO.println s!"OWNER {n} {env.header.moduleNames[idx.toNat]!}"
""".replace("NAMES", json.dumps(list(owners), ensure_ascii=False))
    source += "".join(f"#print axioms {name}\n" for name in owners)
    run = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                         cwd=root, stdout=subprocess.PIPE)
    print(run.stdout, end="")
    run.check_returncode()
    audit(run.stdout, owners)


if __name__ == "__main__":
    result = subprocess.check_output(["lake", "env", "lean", "--deps-json", "Challenge.lean"], cwd=ROOT)
    entry, = json.loads(result)["imports"]
    if (entry["errors"] or not entry["result"]["isModule"] or
            [p["module"] for p in entry["result"]["imports"] if p["module"] != "Init"] != ["Mathlib"]):
        raise ValueError("Challenge must be an independent Mathlib module")
    inspect(validate())
