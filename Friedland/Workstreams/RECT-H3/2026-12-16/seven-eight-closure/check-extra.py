import json
from pathlib import Path

records = [json.loads(s) for s in Path("seven-eight.log").read_text().splitlines()]
seven, eight = records
assert seven["a"] == 7 and eight["a"] == 8
assert not eight["failures"]
wanted = sorted((7, b, b + 5 + t) for b, t in seven["failures"])
seen = sorted(tuple(map(int, s.split()[:3])) for s in Path("extra.log").read_text().splitlines())
assert wanted == seen and len(set(seen)) == len(seen) == 36
print("PASS: 36 seven-row residuals exactly match actual witness log; no eight-row residual")
