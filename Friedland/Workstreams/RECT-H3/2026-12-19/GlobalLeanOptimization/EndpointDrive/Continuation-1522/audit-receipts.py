"""Read only: audit hashes and separate strict, kernel, and verified declarations."""
import hashlib, json
from pathlib import Path
root=Path(__file__).resolve().parent
tasks=['BAND','Arms','D8','Mixed']
rows=[]
for name in tasks:
    stage=root/name
    for m in sorted((stage/'log').glob('*.accepted')):
        ds=m.read_text().splitlines()
        for entry in ds:
            h, f=entry.split(None,1)
            q=stage/f
            assert hashlib.sha256(q.read_bytes()).hexdigest()==h,(h,q)
        s=json.loads((stage/'log'/(m.stem+'.strict')).read_text().splitlines()[-1])
        k=json.loads((stage/'log'/(m.stem+'.kernel')).read_text().splitlines()[-1])
        assert s['exit']==k['exit']==0
        rows.append((name,m.stem,s['wallSeconds'],k['wallSeconds'],s['peakChildKiB'],k['peakChildKiB']))
out='path\tmodule\tstrict_s\tindependent_s\tstrict_peak_KiB\tindependent_peak_KiB\n'
out+=''.join('\t'.join(map(str,r))+'\n' for r in rows)
(root/'ACCEPTANCE.tsv').write_text(out)
for t in tasks:
    a=[r for r in rows if r[0]==t]
    if a: print(t,len(a),round(sum(v[2] for v in a),3),round(sum(v[3] for v in a),3),
                max(v[4] for v in a),max(v[5] for v in a))
