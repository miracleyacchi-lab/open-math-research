"""Summarize recorded successful strict/kernel passes, excluding replay/audit and retries."""
from pathlib import Path
import re,sys,statistics
rx=re.compile(r'^(strict|kernel) exit 0 seconds ([.\d]+) peak_rss_kib (\d+)',re.M)
d=[]
for x in sys.argv[1:]:
    for p in sorted(Path(x).glob('Proof/*.log')):
        s=p.read_text()
        m={k:(float(t),int(r)) for k,t,r in rx.findall(s)}
        if m.keys()=={'strict','kernel'}:
            assert 'sorryAx' not in s
            d.append((p.stem,m))
        else:
            print('excluded nonmatching log',p.stem)
print('sample',len(d))
total=[]
for stage in ('strict','kernel'):
    t=[m[stage][0] for _,m in d]
    print(stage,'sum_s',round(sum(t),3),'min',min(t),'median',statistics.median(t),'max',max(t),'peak_GiB',round(max(m[stage][1] for _,m in d)/2**20,3))
for _,m in d:
    total.append(m['strict'][0]+m['kernel'][0])
print('both','sum_s',round(sum(total),3),'min',round(min(total),3),'median',round(statistics.median(total),3),'max',round(max(total),3))
