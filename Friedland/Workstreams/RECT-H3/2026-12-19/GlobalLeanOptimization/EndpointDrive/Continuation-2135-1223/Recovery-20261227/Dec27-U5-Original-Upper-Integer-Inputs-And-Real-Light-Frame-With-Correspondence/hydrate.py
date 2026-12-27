from pathlib import Path
import hashlib,json
d=Path(__file__).resolve().parent
h=lambda s:hashlib.sha256(s).hexdigest()
for z in json.loads((d/'ARTIFACTS.json').read_text()):
 parts=[]
 for n,s,b in z['parts']:
  v=(d/n).read_bytes();assert h(v)==s and len(v)==b;parts.append(v)
 raw=b''.join(parts);assert len(raw)==z['bytes'] and h(raw)==z['sha256']
 out=d/z['archive'];assert not out.exists() or h(out.read_bytes())==h(raw)
 if not out.exists():out.write_bytes(raw)
 print(z['archive'],len(raw),h(raw))
