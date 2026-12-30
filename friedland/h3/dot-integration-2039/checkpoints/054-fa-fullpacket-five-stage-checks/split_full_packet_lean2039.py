#!/usr/bin/env python3
"""Split exact literal source by genuine proof dependency, no proof editing."""
from pathlib import Path
import json,hashlib
P=Path(__file__).resolve().parent
orig=P/'FAFullPacket1335.all.lean.txt'
if not orig.exists():
 src=P/'FAFullPacket1335.lean'
 assert hashlib.sha256(src.read_bytes()).hexdigest()=='f3b443223dc8ea9ee16f97a90a8aab906f2343cd7da05225e6af3d490c755c8d'
 orig.write_bytes(src.read_bytes())
s=orig.read_text();ns='FAHall2039.FAFullPacket1335'
hdr,body=s.split('namespace '+ns+'\n',1);body=body.rsplit('end '+ns,1)[0]
markers=['theorem labelBound','theorem groupMass','abbrev OwnerGroup','def seatData','abbrev FillerSite']
pos=[0]+[body.index(x)for x in markers]+[len(body)]
names=['Data','Labels','Groups','Reserve','Seats','']
last=None;manifest=[]
for nm,l,h in zip(names,pos,pos[1:]):
 m='FAFullPacket1335'+nm
 hh=hdr if last is None else 'import '+last+'\nopen scoped BigOperators\n'
 # preserve actual source definitions; each stage uses same maxHeartbeats etc.
 text=hh+'namespace '+ns+'\n'+('' if last is None else 'set_option Elab.async false\nset_option maxHeartbeats 30000000\nset_option maxRecDepth 100000\n')+body[l:h]+'end '+ns+'\n'
 (P/(m+'.lean')).write_text(text)
 manifest.append(dict(module=m,sha256=hashlib.sha256(text.encode()).hexdigest(),bytes=len(text),depends=last))
 last=m
(P/'FAFullPacket1335.stage-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(manifest)
