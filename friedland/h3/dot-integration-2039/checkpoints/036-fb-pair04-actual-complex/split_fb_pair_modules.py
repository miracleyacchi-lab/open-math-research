#!/usr/bin/env python3
"""Split fixed source-only certificate into independent exact dependency stages.
No theorem body changed. The monolithic source is retained as .all.lean.txt.
"""
from pathlib import Path
import sys,hashlib,re,json
R=Path(__file__).resolve().parent
for z in map(int,sys.argv[1:]):
 m=f'FBCertPair{z:02d}';p=R/(m+'.lean');s=p.read_text();(R/(m+'.all.lean.txt')).write_text(s)
 ns='RectangularH3.FBOriginalV24.'+m; hdr,body=s.split(f'namespace {ns}\n',1);pref,body=body.split('abbrev K := ZMod 1009\n',1);body=body.rsplit(f'end {ns}',1)[0]
 pos=[0]+[body.index(t) for t in ['def IAAData','def IBAData','def ISAData','theorem pivotANat','def ZAPCData','def ZBPCData','theorem identityANat','def kindVData','def PVPCData','def PWPCData','def IMAData','theorem entryNat']]+[len(body)]
 names=['Data','InvA','InvB','InvS','Pivots','AnnA','AnnB','Kernels','Rows','ProjV','ProjW','InvM','']
 # Most stages import only previous one, preserving exact transitive imports.
 # Data defines namespace K; all later reuse it.
 last=None;out=[]
 for i,(nm,lo,hi) in enumerate(zip(names,pos,pos[1:])):
  n=m+nm
  h=hdr if last is None else f'import {last}\nopen Matrix\nopen scoped BigOperators\n'
  text=h+f'namespace {ns}\n'+pref+('abbrev K := ZMod 1009\n' if last is None else '')+body[lo:hi]+f'end {ns}\n'
  (R/(n+'.lean')).write_text(text);out.append([n,len(text),hashlib.sha256(text.encode()).hexdigest()]);last=n
 print(m,out);(R/(m+'.stages.json')).write_text(json.dumps(out,indent=2)+'\n')
