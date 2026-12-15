"""Validate the precise intersection; this does not do rank elimination."""
from pathlib import Path
import json
before=json.loads(Path("previous_271.json").read_text())
after=json.loads(Path("remaining_249.json").read_text())
rows=[json.loads(x) for x in Path("small_gale.log").read_text().splitlines() if x.startswith("[")]
assert all(z[-3]==z[-2] and z[5]>0 for z in rows)
ok={tuple(z[:4]) for z in rows}
assert len(before)==271 and len(rows)==38
assert [z for z in before if tuple(z) not in ok]==after
assert len(after)==249
print("PASS: 22 certified cases removed, 249 route candidates retained")
