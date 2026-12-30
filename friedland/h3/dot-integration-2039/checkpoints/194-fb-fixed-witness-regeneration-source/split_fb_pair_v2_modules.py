#!/usr/bin/env python3
"""Exact V2 source-only module partition; preserve original generated source.
Actual inverse dependencies imported only at the stage where used.
No verification/proof rewriting or rank search.
"""
from pathlib import Path
import json,sys,hashlib
R=Path(__file__).resolve().parent
ledger=json.loads((R/'FBInverseDedupV2Ledger.json').read_text())
allmods=[]
for z in map(int,sys.argv[1:]):
 m=f'FBCertPair{z:02d}V2';s=(R/(m+'.allV2.lean.txt')).read_text();ns='RectangularH3.FBOriginalV24.'+m
 hdr,body=s.split(f'namespace {ns}\n',1);pref,body=body.split('abbrev K := ZMod 1009\n',1);body=body.rsplit(f'end {ns}',1)[0]
 prov={x['usage']:x['provider'] for x in ledger if x['pair']==z};assert len(prov)==4
 # Imports of inverse providers are delayed. All original helper imports retained.
 hdr='\n'.join(line for line in hdr.splitlines()if not (line.startswith('import ') and line[7:] in prov.values()))+'\n'
 marks=['abbrev IAA','def ZAPCData','def ZBPCData','theorem identityANat','def kindVData','def PVPCData','def PWPCData','abbrev IMA','def idxD','theorem JVactual','-- Literal integer augmentation']
 pos=[0]+[body.index(t) for t in marks]+[len(body)]
 names=['Data','Pivots','AnnA','AnnB','Kernels','Rows','ProjV','ProjW','MRef','Entry','Local','']
 last=None;out=[]
 for i,(nm,lo,hi) in enumerate(zip(names,pos,pos[1:])):
  n=m+nm;extra=[]
  if nm=='Pivots':extra=sorted(set(prov[k]for k in ('IA','IB','IS')))
  if nm=='MRef':extra=[prov['IM']]
  h=hdr if last is None else f'import {last}\n'+''.join(f'import {x}\n'for x in extra)+'open Matrix\nopen scoped BigOperators\n'
  text=h+f'namespace {ns}\n'+pref+('abbrev K := ZMod 1009\n' if last is None else '')+body[lo:hi]+f'end {ns}\n'
  p=R/(n+'.lean');assert not p.exists();p.write_text(text);out.append(dict(module=n,size=len(text),sha256=hashlib.sha256(text.encode()).hexdigest(),imports=([last] if last else [])+extra));last=n
 allmods+=out;print(m,len(out))
(R/'FB-AllPairs-V2-StageManifest.json').write_text(json.dumps(allmods,indent=2)+'\n');print('TOTAL',len(allmods))
