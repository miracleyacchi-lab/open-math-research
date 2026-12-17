"""Recreate the timing-only union of the exact two Lean source files."""
from pathlib import Path
import sys

first, last, out = (Path(p) for p in sys.argv[1:])
sources = [first.read_text().splitlines(), last.read_text().splitlines()]
imports = [
    line
    for lines in sources
    for line in lines
    if line.startswith("import ") and line != "import MainChart129"
]
body = [line for lines in sources for line in lines if not line.startswith("import ")]
out.write_text("\n".join(dict.fromkeys(imports)) + "\n\n" + "\n".join(body) + "\n")
