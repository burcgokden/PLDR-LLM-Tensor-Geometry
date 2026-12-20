"""Audit transitive axioms in exactly the modules selected for a kernel replay."""
import json
from pathlib import Path
import subprocess

BODY = r"""
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut wanted : NameSet := {}
  for m in WANTED do wanted := wanted.insert m
  let mut loaded : NameSet := {}
  for m in env.header.moduleNames do
    if wanted.contains m then loaded := loaded.insert m
  unless loaded.toList == wanted.toList do throwError "Incomplete import set"
  let mut seen : NameSet := {}
  let mut names := #[]
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if wanted.contains mod then
        if info.isAxiom then throwError "Axiom declaration {name} in {mod}"
        if info.isTheorem then
          seen := seen.insert mod
          names := names.push name
  if names.isEmpty then throwError "Empty theorem inventory"
  for name in names do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"Audited {names.size} theorems in {seen.toList.length} of {wanted.toList.length} modules"
"""


def audit_modules(folder: Path, modules: set[str], output: Path):
    names = sorted(modules)
    imports = "".join(f"import all {m}\n" for m in names)
    requested = "#[" + ", ".join("`" + m for m in names) + "]"
    source = "module\n" + imports + BODY.replace("WANTED", requested)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=folder, text=True,
                            input=source, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    (output / "theorems.log").write_text(result.stdout)
    result.check_returncode()
    (output / "modules.json").write_text(json.dumps(names, indent=2) + "\n")
