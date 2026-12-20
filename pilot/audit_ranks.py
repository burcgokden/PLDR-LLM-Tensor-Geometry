"""Verify the stored panel identities and exact implications of the rank records offline."""
from fractions import Fraction
import gzip
import json
from math import isqrt

from audit_panel import ROOT, RECORD, REFERENCE, audit, levels, decode, digest, read, require, valid_sha

MANIFEST = "05ab6d923c1dcf177296a9811c1fb81cc11744b5c81f10d87c572d38e67cb929"
ORIGINAL = {"m1-h12": [(14, 2065), (96, 2013)], "m1-h10": [(138, 2004)]}
REWEIGHTED = {"m1-h12": [(115, 1999)], "m1-h10": [(138, 1995)]}


def manifest(root):
    raw = (root / "SHA256SUMS").read_bytes()
    require(digest(raw) == MANIFEST, "Unexpected checksum inventory")
    names = set()
    for line in raw.decode().splitlines():
        value, name = line.split("  ")
        require(name not in names and valid_sha(value) and digest((root / name).read_bytes()) == value,
                f"Duplicate or changed input {name}")
        names.add(name)
    require(len(names) == 139 and {"panel_ranks.json", RECORD.name, "panel_reweighted.json"} <= names,
            "Missing data")


def fields(obj, names):
    require(type(obj) is dict and set(obj) == set(names.split()), f"Expected fields {names}")


def integer(n, lo=0, hi=None):
    require(type(n) is int and lo <= n and (hi is None or n <= hi), "Invalid integer")
    return n


def rational(s):
    require(type(s) is str, "Expected a fraction string")
    x = Fraction(s)
    require(str(x) == s and x >= 0, "Invalid or unreduced rational")
    return x


def bounds(item):
    fields(item, "lo hi radius")
    lo = integer(item["lo"], 1)
    hi = integer(item["hi"], lo+1)
    radius = rational(item["radius"])
    require(radius < 1, "Inconclusive Gram radius")
    return lo*(1-radius), hi*(1+radius)


def full(item, stack):
    fields(item, "stack M L V left right mass rho lower upper ratio_lower full_at_1e9")
    require(item["stack"] == stack and all(valid_sha(item[k]) for k in ("M", "L", "V")),
            "Invalid factor identity")
    a, b = bounds(item["left"])
    c, d = bounds(item["right"])
    rho = isqrt(integer(item["mass"])) + isqrt(4096*2079//4) + 2
    lower = (a*c/2**56-rho)/2**72
    upper = (b*d/2**56+rho)/2**72
    require(integer(item["rho"]) == rho and rational(item["lower"]) == lower and
            rational(item["upper"]) == upper and rational(item["ratio_lower"]) == lower/upper and
            item["full_at_1e9"] is True and lower*10**9 > upper, "Full count not certified")
    return str(lower/upper)


def trace(item, q, cap):
    fields(item, "q rows eta call T cap")
    integer(item["call"], 1, 64)
    integer(item["eta"], 1)
    cost = rational(item["T"])
    require(valid_sha(item["rows"]) and integer(item["q"], 1, 2079) == q and
            integer(item["cap"], 0, 2079) == cap == 2079-q+cost.numerator//cost.denominator,
            "Invalid trace certificate")
    return cap


def check(witness, original, weighted):
    """Use the already audited (model, head) roster. No matrix products are inferred here."""
    ids = {f'm{r["model"]}-h{r["head"]:02d}': r["stack"] for r in witness["heads"]}
    require(len(ids) == len(witness["heads"]) == 70, "Duplicate or missing head")
    result = {}
    for label, data, expected in [("original", original, ORIGINAL), ("weighted", weighted, REWEIGHTED)]:
        fields(data, " ".join(expected))
        caps = result[label] = {}
        for name, pairs in expected.items():
            item = data[name]
            positive = label == "original" and name == "m1-h12"
            fields(item, "stack trace equal_weights" if positive else "stack trace")
            require(valid_sha(item["stack"]) and item["stack"] == ids.get(name), "Stack mismatch")
            records = item["trace"]
            require(type(records) is list and len(records) == len(pairs), "Missing or extra trace")
            caps[name] = [trace(r, *pair) for r, pair in zip(records, pairs, strict=True)]
            if positive:
                result["ratio_lower"] = full(item["equal_weights"], ids[name])
    return result


def audit_ranks(witness):
    manifest(ROOT)
    return check(witness, read(ROOT / "panel_ranks.json"), read(ROOT / "panel_reweighted.json"))


if __name__ == "__main__":
    raw = RECORD.read_bytes()
    require(digest(raw) == REFERENCE, "Changed panel transcript")
    panel = decode(gzip.decompress(raw))
    audit(panel)
    print(json.dumps(dict(audit_ranks(panel), checks=levels(True, ranks=True)), indent=2))
