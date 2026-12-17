import json
from pathlib import Path

logs = [json.loads(s) for s in Path("small-gates.log").read_text().splitlines()]
data = json.loads(Path("gap_data.json").read_text())
high = sorted([x["a"], b, t] for x in logs[:2]
              for b, t in x["failures"] if t >= 21)
assert high == sorted(data["t_ge_21"]) and len(high) == len({tuple(x) for x in high}) == 97
six = logs[1]["failures"]
assert len(six) == 150
assert sum(b <= 30 for b, _ in six) == 50
assert sum(b > 30 and t <= 20 for b, t in six) == 45
assert sum(b > 30 and t >= 21 for b, t in six) == 55
assert all(x["counts"]["fail"] == 0 and not x["failures"] for x in logs[2:])
print("PASS: 97-list exact; six-row residual 50 inherited, 45 low, 55 high")
