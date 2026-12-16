"""Check Lean declaration identities and optionally compare an external article.

A built Lean library is required. Only PDF comparison uses Poppler's pdftotext.
These checks cannot compare mathematical meanings.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import unicodedata

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "correspondence.json"
NUMBERS = ROOT / "pdf-labels.json"

CLAIM = re.compile(r"\b(Theorem|Lemma|Proposition|Corollary|Example)\s+([A-Z0-9]+\.\d+)"
                   r"\s+\(([^()]+)\)\.")
REFERENCE = re.compile(r"\\(eqref|ref)\{([^}]+)\}")
MODULE = re.compile(r"PLDRGeometry\.[A-Za-z_][A-Za-z_0-9]*")
QUALIFIED = re.compile(r"PLDR(?:\.[A-Za-z_][A-Za-z_0-9]*)+")
BOUNDARY = "APPENDIX E. CORRESPONDENCE WITH THE LEAN FORMALIZATION"
TABLE_TITLE = "Scope of the formal checks by result"
# Both section-based numbers and plain integer numbers occur in distributed PDFs.
CAPTION = re.compile(r"\bTable ((?:(?:[A-Z]|[1-9]\d*)\.)?[1-9]\d*): " + re.escape(TABLE_TITLE) + r"\.")
HEAD = "Result Module Declaration Scope"
AFTER_TABLE = "From finite arrays to prices."


def read_pdf(path):
    """Extract text in content stream order so each table cell stays together."""
    path = Path(path).expanduser().resolve()
    if not path.is_file():
        raise SystemExit(f"Article PDF does not exist: {path}")
    try:
        output = subprocess.check_output(["pdftotext", "-raw", "-enc", "UTF-8",
                                          str(path), "-"], encoding="utf-8")
    except FileNotFoundError:
        raise SystemExit("Install Poppler's pdftotext to check the article PDF.") from None
    return unicodedata.normalize("NFKC", output)


def compact(text):
    # Superscripts, line wrapping and cell boundaries can introduce spaces.
    return "".join(text.split())


def table_text(appendix):
    """Find the proof map by its title and check its printed references and headers."""
    appendix = " ".join(appendix.split())
    captions = list(CAPTION.finditer(appendix))
    if len(captions) != 1:
        raise ValueError("Expected one complete correspondence table caption")
    caption = captions[0]
    number = caption[1]
    table, end, after = appendix[caption.end():].partition(AFTER_TABLE)
    if not end or not table.strip().startswith(HEAD):
        raise ValueError("Cannot locate the complete correspondence table")
    reference = re.compile(r"\bTable " + re.escape(number) + r"(?=\s)")
    if not reference.search(appendix[:caption.start()]) or not reference.search(after):
        raise ValueError("Correspondence table references disagree with its caption")
    table = re.sub(r"TENSOR RESTRICTION AND NEXT-TOKEN RESPONSE IN PLGA \d+ ", "", table)
    table = table.strip().removeprefix(HEAD)
    continued = f"TABLE {number}. {TABLE_TITLE} (continued). {HEAD}"
    table = table.replace(continued, "")
    if HEAD in table or TABLE_TITLE in table:
        raise ValueError("Unexpected correspondence table continuation heading")
    return compact(table)


def visible(text, numbers):
    """Resolve the notation used in the manifest's reference and scope fields."""
    def number(match):
        kind, label = match.groups()
        if label not in numbers:
            raise ValueError(f"Unknown reference {label}")
        value = numbers[label]
        return f"({value})" if kind == "eqref" else value

    text = REFERENCE.sub(number, text)
    for token, replacement in ((r"\par", " "), (r"\S", "§"), ("~", " "), ("--", "–"),
                               (r"\(", ""), (r"\)", ""), (r"\le", "≤"), (r"\PS", "P"),
                               (r"\R", "R"), ("_", ""), ("^", ""), ("{", ""), ("}", "")):
        text = text.replace(token, replacement)
    return text


def check_paper(text, manifest, numbers):
    """Check the proof map. A supplied PDF text also checks headings and all table fields."""
    if manifest.get("version") != 4 or not all(manifest.get(k) for k in ("claims", "locations", "rows")):
        raise ValueError("Unsupported or empty proof map")
    claims = manifest["claims"]
    if numbers.keys() != claims.keys() | manifest["locations"].keys():
        raise ValueError("PDF labels and proof map differ")
    table = None
    if text is not None:
        body, boundary, appendix = text.partition(BOUNDARY)
        if not boundary or re.search(r"\bLean\b", body, re.I):
            raise ValueError("Expected Lean references only in the correspondence appendix")
        if "APPENDIX B. FINITE CERTIFICATES FOR THE AUXILIARY WIRE" not in body:
            raise ValueError("Missing finite certificate appendix")
        if "APPENDIX D. REPRODUCIBILITY OF THE NUMERICAL EXAMPLES" not in body or "(D.1)" not in body:
            raise ValueError("Missing numerical appendix or first numbered equation")
        headings = [(kind.lower(), num, " ".join(title.split()))
                    for kind, num, title in CLAIM.findall(body)]
        expected = [(item["kind"], numbers[label], item["title"]) for label, item in claims.items()]
        if not headings or sorted(headings) != sorted(expected):
            raise ValueError("Numbered statement kinds, numbers or titles differ from the PDF")

        # Poppler emits the stacked numerator and denominator as consecutive digits.
        mixed = "df(0)=0,H(X,Y):=12d2f(0)[X,Y]=JΠ(XTY)."
        if compact(body).count(mixed + "(" + numbers["eq:response"] + ")") != 1:
            raise ValueError("Unexpected mixed derivative normalization or response display")
        table = table_text(appendix)
    checks = {}
    mapped = set()
    for i, row in enumerate(manifest["rows"], 1):
        label = row["label"]
        if label not in [name for _, name in REFERENCE.findall(row["reference"])]:
            raise ValueError(f"Missing primary reference at row {i}")
        fields = [visible(row["reference"], numbers)]
        names = []
        if not row["modules"] or not row["scope"].strip():
            raise ValueError(f"Missing declarations or scope at row {i}")
        for module, entries in row["modules"].items():
            if not MODULE.fullmatch(module) or not entries:
                raise ValueError(f"Invalid module or empty declarations for {label}")
            fields.append(module.removeprefix("PLDRGeometry."))
            for name in entries:
                if not QUALIFIED.fullmatch(name) or checks.setdefault(name, module) != module:
                    raise ValueError(f"Invalid declaration or conflicting module for {name}")
                short = name.removeprefix("PLDR.").removeprefix("Coding.").removeprefix("Wires.")
                if module == "PLDRGeometry.FiniteSelector":
                    short = short.removeprefix("FiniteSelector.")
                names.append(short)
        fields.extend(names)
        fields.append(visible(row["scope"], numbers))
        if table is not None:
            for field in fields:
                token = compact(field)
                if not token or not table.startswith(token):
                    raise ValueError(f"PDF table row {i} ({label}) differs at {field!r}")
                table = table[len(token):]
        mapped.add(label)
    if table or claims.keys() - mapped or not checks:
        raise ValueError("Incomplete table or unmapped numbered statements")
    return checks


def resolve(checks):
    """Resolve constants and check their defining module in the imported environment."""
    entries = ",\n    ".join(f"(``{n}, `{m})" for n, m in checks.items())
    program = """import PLDRGeometry
open Lean in
run_cmd do
  let env ← getEnv
  let pairs : Array (Name × Name) := #[
    """ + entries + """]
  for (decl, expected) in pairs do
    let some info := env.find? decl | throwError "Unknown declaration {decl}"
    unless info.isTheorem do throwError "Expected a theorem at {decl}"
    let some idx := env.getModuleIdxFor? decl | throwError "Missing module for {decl}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == expected do throwError "{decl} comes from {actual}, expected {expected}"
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                   input=program, text=True, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", type=Path, default=os.environ.get("PLDR_MANUSCRIPT_PDF"),
                        help="Compare the proof map to a separately obtained article PDF")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    numbers = json.loads(NUMBERS.read_text(encoding="utf-8"))
    text = read_pdf(args.pdf) if args.pdf is not None else None
    checks = check_paper(text, manifest, numbers)
    resolve(checks)
    if text is None:
        print(f"Checked {len(manifest['rows'])} proof map rows. PDF comparison was omitted.")
    else:
        print(f"Matched {len(manifest['claims'])} numbered headings and "
              f"{len(manifest['rows'])} rows of the correspondence table in the supplied PDF.")
    print(f"Resolved {len(checks)} Lean theorems and their defining modules.")
