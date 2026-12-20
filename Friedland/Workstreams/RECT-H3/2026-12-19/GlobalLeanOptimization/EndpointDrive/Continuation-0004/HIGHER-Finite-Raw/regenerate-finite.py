#!/usr/bin/env python3
"""Regenerate the original HIGHER §4 integer selection, without a full point table."""
import hashlib, json
from collections import Counter
from pathlib import Path
p=Path(__file__).parent
src=(p/'higher-pinned.py').read_bytes()
assert hashlib.sha1(b'blob '+str(len(src)).encode()+b'\0'+src).hexdigest()=='d6af8e9d509c326750194adc5cd5474ed0291b18'
d={'__name__':'higher'}
exec(compile(src,'higher-pinned.py','exec'),d)
out=[]; root=hashlib.sha256(); j=0
for b in range(65,350):
    data=Counter(); hs=Counter(); n=0; cnt=0; h=hashlib.sha256()
    for a,b,E,lo,hi in d['formats'](b,b+1):
        row=d['charged'](a,b,E,lo)
        if not row: raise ArithmeticError((a,b,E,lo,hi))
        k,height,p0,t=row
        data[k,t]+=1; hs[height]+=1
        n+=1;cnt+=hi-lo+1
        h.update(f'{a},{b},{E},{lo},{hi}:{k},{height},{p0},{t}\n'.encode())
    o=dict(b=b, intervals=n, triples=cnt, heights=sorted(hs.items()), hints=list(data), exact_sha256=h.hexdigest())
    z=json.dumps(o,separators=(',',':'),ensure_ascii=False)
    out.append(z); root.update((z+'\n').encode())
    j+=1
    if j%25==0: print('completed through b',b,flush=True)
f=p/'finite-interval-hints-65-349.jsonl'
f.write_bytes(('\n'.join(out)+'\n').encode())
print('intervals',sum(json.loads(r)['intervals'] for r in out),'triples',sum(json.loads(r)['triples'] for r in out),'sha256',root.hexdigest(),flush=True)
