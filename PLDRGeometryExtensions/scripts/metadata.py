"""Validate provenance and enforce this project's selected proof contract."""
from pathlib import Path
import hashlib
import json
import re

import jsonschema
import yaml
from audit import QUALIFIED

ROOT = Path.cwd()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SCHEMA = "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce"


def unique(pairs):
    result = {}
    for key, value in pairs:
        if not isinstance(key, str) or key in result:
            raise ValueError(f"Duplicate or invalid key {key!r}")
        result[key] = value
    return result


class StrictLoader(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        return unique(self.construct_pairs(node, deep=deep))


def validate(root=ROOT):
    pinned = (Path(__file__).resolve().with_name("v0.4.schema.json")).read_bytes()
    if hashlib.sha256(pinned).hexdigest() != SCHEMA:
        raise ValueError("Changed v0.4 schema")
    doc = yaml.load((root / "formalization.yaml").read_text(), Loader=StrictLoader)
    jsonschema.Draft7Validator(json.loads(pinned)).validate(doc)
    cfg = json.loads((root / "comparator.json").read_text(), object_pairs_hook=unique)
    names = cfg["theorem_names"]
    if (not isinstance(names, list) or not names or len(names) != len(set(names))
            or any(not re.fullmatch(QUALIFIED, n) for n in names)):
        raise ValueError("Select distinct, fully qualified theorem names")
    expected = dict(solution_module="Solution", challenge_module="Challenge", definition_names=[],
                    theorem_names=names, permitted_axioms=cfg["permitted_axioms"])
    if cfg != expected or doc["version"] != "v0.4":
        raise ValueError("Unexpected Comparator configuration or metadata version")
    status = doc["status"]
    for allowed in [cfg["permitted_axioms"], status["axioms"]]:
        if set(allowed) != AXIOMS or len(allowed) != len(AXIOMS):
            raise ValueError("Unexpected permitted axioms")
    if status["sorry_count"] or status["sorry_in_definitions"]:
        raise ValueError("Unfinished solution")
    rows = doc["alignment"]["statements"]
    owners = unique((row["lean"], row["module"]) for row in rows)
    if owners.keys() != set(names) or any(row["status"] != "proved" for row in rows):
        raise ValueError("Require exactly one proved alignment per selected name")
    return {name: owners[name] for name in names}


if __name__ == "__main__":
    print(f"Validated v0.4 metadata and {len(validate())} alignments")
