#!/usr/bin/env python3
"""Source-only exact downstream import adapt, same FQNs and unchanged
proof bodies. Pass the explicit old:new:oldSHA and import name mappings
OLDIMPORT=NEWIMPORT. No Lean run, no new rank test, no overwrite."""
import sys,re,hashlib,json
from pathlib import Path
W=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x).hexdigest()
assert len(sys.argv)>=3
old,new,want=sys.argv[1].split(':');assert old!=new
mp=dict(x.split('=') for x in sys.argv[2:]);assert mp and all(a!=b for a,b in mp.items())
p=W/(old+'.lean');raw=p.read_bytes();assert sha(raw)==want
text=raw.decode();modified=[]
for a,b in mp.items():
 pattern=r'^import '+re.escape(a)+r'$';assert len(re.findall(pattern,text,re.M))==1,a
 text=re.sub(pattern,'import '+b,text,flags=re.M);modified.append([a,b])
orig_nonimp=[l for l in raw.decode().splitlines(keepends=True) if not l.startswith('import ')]
new_nonimp=[l for l in text.splitlines(keepends=True) if not l.startswith('import ')]
assert orig_nonimp==new_nonimp
q=W/(new+'.lean');assert not q.exists()
q.write_text(text)
audit=W/(old+'Type.lean');a=audit.read_text() if audit.exists() else None
if a is not None:
 t=W/(new+'Type.lean');assert not t.exists()
 t.write_text(a.replace('import '+old+'\n','import '+new+'\n'))
d={'status':'source only; strict/type/K pending','old':old,'old_sha':want,'new':new,'new_sha':sha(q.read_bytes()),'changed_imports':modified}
r=W/(new+'.import-adapt.json');assert not r.exists();r.write_text(json.dumps(d,indent=2)+'\n')
print(json.dumps(d))
