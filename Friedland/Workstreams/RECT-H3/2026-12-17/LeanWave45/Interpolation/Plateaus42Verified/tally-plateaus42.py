#!/usr/bin/env python3
"""C-only distinct key tally against the five checked Early53Reduction batches."""
import sys,runpy,hashlib,json
from pathlib import Path
from re import findall
base=Path(sys.argv[1])
tally = runpy.run_path(str(base/'tally48/count.py'))
report = base/'report47/Early47Report.log'
src = base/'Early53Reduction.lean'
atlas = base/'Early48AtlasPair.lean'
tally['signed'](report)
keys = tally['parse_report'](report)
assert 'import Early48AtlasPair' in src.read_text()
names = findall(r'^import (Early48Batch\w+)$',atlas.read_text(),flags=8)
assert len(names) == 5
lookup = [base/('pilot48' if name.endswith('Pilot') else name.replace('Early48Batch','batch48',1))/(name+'.lean')
          for name in names]
prior = set()
for p in lookup:
    rs = set(tally['records'](p))
    assert not (rs & prior)
    prior.update(rs)
remain = keys-prior
new = {(15,64,149),(18,50,124),(19,34,90)}
assert new <= remain
before, after = tally['summary'](remain), tally['summary'](remain-new)
gain = tally['summary'](new)
assert before==(16016,86847) and gain==(3,12) and after==(16013,86835)
paths = [report,src,atlas,base/'tally48/count.py']
paths += lookup + [p.with_suffix('.log') for p in lookup]
print(json.dumps(dict(baseline="Early53Reduction via the five checked Early48AtlasPair batches and the signed report",
                     status="C-only key count, not full Lean proof or global disjoint statement",
                     input_sha256={str(p.relative_to(base)):hashlib.sha256(p.read_bytes()).hexdigest()
                                   for p in paths},
                     added_keys=[dict(a=a,b=b,E=d,lo=l,hi=h,R=r) for a,b,d in sorted(new)
                                 for l,h,r in [tally['interval']((a,b,d))]],
                     before=before,distinct_gain=gain,after=after),indent=2))
