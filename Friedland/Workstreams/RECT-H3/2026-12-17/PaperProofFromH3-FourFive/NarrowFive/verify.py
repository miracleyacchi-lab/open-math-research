from pathlib import Path
import json
from collections import Counter
expected=json.loads(Path("RANK-REQUESTS.json").read_text())
actual=list(map(json.loads,Path("REPLAY.log").read_text().splitlines()))
assert actual==expected
assert len(actual)==126
print("PASS byte-decoded full endpoint list",len(actual))
print("max columns",max(a[-1] for a in actual),"total columns",sum(a[-1] for a in actual))
print("seed offset",dict(Counter(a[3]-(7400000+100000*a[0]+100*a[1]+a[2]) for a in actual)))
