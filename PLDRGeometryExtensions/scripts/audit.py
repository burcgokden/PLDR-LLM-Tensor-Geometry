"""Parse a single Lean invocation without losing repeated or malformed rows."""
import re

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
QUALIFIED = r"[\w']+(?:\.[\w']+)+"
REPORT = re.compile(rf"'({QUALIFIED})' (?:depends on axioms: \[([\w., ]+)\]|does not depend on any axioms)")


def parse(output, owners=None):
    modules, reports = {}, {}
    for line in output.splitlines():
        if not line.strip():
            continue
        row = re.fullmatch(r"OWNER (\S+) (\S+)", line)
        if row:
            name, module = row.groups()
            if owners is None or name in modules or owners.get(name) != module:
                raise ValueError(f"Repeated or unexpected module row {line}")
            modules[name] = module
            continue
        row = REPORT.fullmatch(line)
        if not row:
            raise ValueError(f"Malformed Lean report {line}")
        name, values = row.groups()
        axioms = [a.strip() for a in values.split(",")] if values else []
        if name in reports or (owners is not None and name not in owners):
            raise ValueError(f"Repeated or unknown axiom report {name}")
        if set(axioms) - ALLOWED or len(set(axioms)) != len(axioms):
            raise ValueError(f"Invalid axiom list for {name} {axioms}")
        reports[name] = axioms
    if owners is not None and (modules != owners or reports.keys() != owners.keys()):
        raise ValueError("Missing module or axiom report")
    return reports
