import re, json
from pathlib import Path
files = sorted(Path('.').glob('*.accepted'), key=lambda p: re.sub(r'\d+',lambda m:f'{int(m[0]):08}',p.name))
print('module\tstrict_s\tstrict_peak_KiB\tkernel_s\tkernel_peak_KiB')
for p in files:
    source = p.read_text()
    fact = []
    for end in ['strict.log','kernel.log']:
        log, = (Path(x.split()[-1]) for x in source.splitlines() if x.endswith(end))
        record=json.loads(log.read_text().splitlines()[-1])
        assert record['exit']==0
        fact.extend([f"{record['wallSeconds']:.3f}",str(record['peakChildKiB'])])
    print('\t'.join([p.stem,*fact]))
