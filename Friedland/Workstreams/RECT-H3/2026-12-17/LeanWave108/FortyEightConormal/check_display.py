"""Check the literal jac28 display without importing its unrelated terminal chain."""
from hashlib import sha256
from pathlib import Path
import sys
p = Path(sys.argv[1]) / "ActualJacobian28.lean"
if sha256(p.read_bytes()).hexdigest() != "52fe09fcaa5cb0c789104e6cabf5ee1e1ed0ed7b5023938b88531d13b65a18dd":
    raise SystemExit("Different version of ActualJacobian28")
def display(path, start):
    s=path.read_text()
    return s[s.index(start):].split("\n\n", 1)[0]
base = display(p, "def jac28 ").replace("def jac28", "abbrev rawJac").replace("Vel28", "Velocity").replace("TripleMarks28", "Marks")
if display(Path(__file__).with_name("MixedContactLocal.lean"), "abbrev rawJac ") != base:
    raise SystemExit("Jacobian display mismatch")
print("MATCH: jac28 after transparent mark/velocity aliases; no check of terminal dependencies")
