#!/usr/bin/env python3
"""Check Lean source files across the checkout before building.

Scanner functions adapt scripts/source_requirements.py. See NOTICE for the
upstream revision and license.
"""
import os
import re
from pathlib import Path

COMMENT_MARKER = re.compile(r"/-|-/")
# Lean 4 Init/Meta/Defs.lean identifier characters; Python Unicode classes
# are broader. A qualified identifier also continues across a dot.
ID_LETTER_LIKE = (
    r"\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
    r"\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
    r"\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
)
ID_FIRST = rf"A-Za-z_{ID_LETTER_LIKE}"
ID_REST = rf"{ID_FIRST}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
IDENTIFIER_CONTINUATION = re.compile(rf"[{ID_REST}]|\.[{ID_FIRST}«]")


def has_module_header(text: str) -> bool:
    """Recognize the initial marker, without confusing comments with headers.

    Documentation comments are commands, not header whitespace. Do not strip a
    BOM or arbitrary Unicode whitespace: Lean's header parser does not either.
    This cheap check precedes installation; execute confirms with --deps-json.
    """
    index = 0
    while index < len(text):
        if text[index] in " \r\n":
            index += 1
        elif text.startswith("--", index):
            end = text.find("\n", index + 2)
            index = len(text) if end < 0 else end + 1
        elif text.startswith("/-", index) and not text.startswith(("/--", "/-!"), index):
            # Lean consumes the character after the plain opener before
            # scanning its body (unlike nested openers). Match its parser.
            index += 3
            depth = 1
            while depth:
                marker = COMMENT_MARKER.search(text, index)
                if marker is None:
                    break
                depth += 1 if marker.group() == "/-" else -1
                index = marker.end()
            if depth:
                return False
        else:
            return text.startswith("module", index) and (
                IDENTIFIER_CONTINUATION.match(text, index + 6) is None
            )
    return False


def physical_lines(text: str) -> int:
    """LF/CRLF lines; an unterminated final line counts, a final LF adds none."""
    return text.count("\n") + int(bool(text) and not text.endswith("\n"))


def lean_source_files(root: Path) -> list[Path]:
    """Lean source paths, including contained projects and symlinks to reject.

    Lake configuration shares the line cap, but is exempt from module headers.
    Never traverse symlinks or Git internals.
    """
    files = []
    for directory, subdirectories, names in os.walk(root, followlinks=False):
        subdirectories[:] = sorted(
            name for name in subdirectories
            if name not in {".git", ".lake"} and not (Path(directory) / name).is_symlink()
        )
        for name in sorted(names):
            path = Path(directory) / name
            if name.endswith(".lean") and (path.is_symlink() or path.is_file()):
                files.append(path)
    return files


def check(root: Path, projects=(".",)) -> int:
    required = {root / project / "Challenge.lean" for project in projects}
    for path in required:
        if not path.is_file():
            print("Missing", path)
            return 1
    failed = False
    for path in lean_source_files(root):
        relative = path.relative_to(root)
        if path.is_symlink():
            print(f"{relative}: must be a regular Lean file, not a symbolic link")
            failed = True
            continue
        try:
            text = path.read_bytes().decode("utf-8")
        except UnicodeDecodeError:
            print(f"{relative}: source is not valid UTF-8")
            failed = True
            continue
        if path.name != "lakefile.lean" and not has_module_header(text):
            print(f"{relative}: must use the module header keyword")
            failed = True
        if path.name == "Challenge.lean":
            lines, size = physical_lines(text), len(text.encode("utf-8"))
            if lines > 300 or size > 32 * 1024:
                print(f"Warning, {relative} uses {lines} lines and {size} bytes")
            if lines > 1000 or size > 100 * 1024:
                print("Challenge exceeds 1,000 lines or 100 KiB")
                failed = True
            # Require our canonical header. The --deps-json check after setup
            # also asks Lean to parse imports (including multi-line imports).
            if not re.match(r"\Amodule\r?\n(?:\r?\n)*(?:public )?import Mathlib\r?\n", text):
                print("Challenge must import only Mathlib")
                failed = True
            if len(re.findall(r"(?m)^\s*(?:public\s+)?import\b", text)) != 1:
                print("Unexpected Challenge import")
                failed = True
        if physical_lines(text) > 10_000:
            print(f"{relative}: exceeds 10,000 lines; split into smaller modules")
            failed = True
    return int(failed)


def check_repository(root):
    """Check all Lean projects, including the manuscript library."""
    folder = root / "PLDRGeometryExtensions"
    names = {"IntegralRecovery", "PolarizationPrices", "GramIdentifiability",
             "CyclicObservability", "ResponseSpectrum", "RecoveryRates"}
    if {p.parent.name for p in folder.glob("*/comparator.json")} != names:
        print("Expected six extension project configurations")
        return 1
    return check(root, sorted(Path("PLDRGeometryExtensions") / name for name in names))


if __name__ == "__main__":
    raise SystemExit(check_repository(Path(__file__).resolve().parents[2]))
