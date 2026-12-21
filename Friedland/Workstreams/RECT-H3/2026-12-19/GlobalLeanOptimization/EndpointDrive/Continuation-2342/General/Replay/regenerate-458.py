"""Apply unchanged archived generator functions only to format (4,5,8)."""
import hashlib
import sys
from pathlib import Path
from replay_binary import POINTS
ROOT = Path(__file__).resolve().parent
source = (ROOT / "materialize_binary.py").read_text()
source = source.replace("from replay_more import POINTS as B", "")
ns = {}
exec(compile(source.split("def main():", 1)[0], "materialize_binary.py", "exec"), ns)
out = ns["render"](4, 5, 8, POINTS[(4, 5, 8)])
assert hashlib.sha256(out).hexdigest() == "fa688e33e1164ffc61ab57ae76f8ba67b9f3f66ff9b5e76db71f4a1a4fbb744a"
destination = Path(sys.argv[1])
if destination.exists():
    assert destination.read_bytes() == out
else:
    with destination.open("xb") as handle:
        handle.write(out)
