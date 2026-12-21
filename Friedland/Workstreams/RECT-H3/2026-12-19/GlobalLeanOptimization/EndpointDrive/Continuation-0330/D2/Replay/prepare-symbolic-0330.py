#!/usr/bin/env python3
"""Repartition unproved source from pinned 0134 archive; no Lean or acceptance."""
from pathlib import Path
import re
B='GF5ShardF42772'
W=Path('work')
P=Path('deps-0134/unpacked/General/Pending')
ns='namespace RectangularH3.Packed5.'+B
end='\nend RectangularH3.Packed5.'+B+'\n'
opts='\n'+ns+'\nset_option maxRecDepth 16384\nset_option maxHeartbeats 96000000\n\n'
def out(m,s):
 p=W/(m+'.lean')
 assert not p.with_suffix('.accepted').exists(),p
 q=p.with_suffix('.patch');q.write_text(s);q.replace(p)
raw=(P/(B+'C43.lean')).read_text()
last=raw.rindex('\nend RectangularH3.')
xs=[m.start() for m in re.finditer(r'^theorem ',raw,re.M)]
prefix=raw[:xs[0]]; tail=raw[last:]
decls=[raw[x:y] for x,y in zip(xs,xs[1:]+[last])]
assert prefix+''.join(decls)+tail==raw
i=0; mods=[]
while i<len(decls):
 j=i+1 if decls[i].startswith('theorem don__') else min(i+4,len(decls))
 while j>i+1 and any(x.startswith('theorem don__') for x in decls[i:j]):j-=1
 n=B+'C43Part'+str(len(mods))+'v0330'
 out(n,prefix+''.join(decls[i:j])+tail);mods.append(n);i=j
out(B+'C43',''.join('import '+m+'\n' for m in mods))
(W/(B+'C43.modules')).write_text('\n'.join(mods+[B+'C43'])+'\n')
defs={}
for p in sorted(P.glob(B+'P*.lean')):
 if p.stem.endswith('ProductsAll'):continue
 s=p.read_text()
 if ns not in s:continue
 body=s[s.index(ns):];i=body.rindex('\nend RectangularH3.')
 d={m[1]:m[0] for m in re.finditer(r'^theorem (\w+)\b.*?(?=^theorem |\Z)',body[:i],re.M|re.S)}
 assert d,p
 defs[p.stem]=d
def move(src,suffix,names):
 dst=B+suffix+'0330'
 defs[dst]={n:d for n,d in list(defs[B+src].items()) if n in names}
 assert len(defs[dst])==len(names),(dst,names)
 for n in names:del defs[B+src][n]
move('P0','FirstInverseProducts',('Id2','Id31','Id108','Id144','mulQR','mulQS','mulRad','mulDon'))
move('P14','FixedPackedCombinators',('packedProduct31_33_31','packedProduct2_31_31','packedProduct2_31_2','packedRel108_31','packedRel31_33'))
move('P16','PhysicalRadialReadback',('link_rad','link_joined'))
move('P16','PhysicalDonorReadback',('link_don',))
actual=(P/(B+'VQR.lean')).read_text()
parts={m[1]:m[0] for m in re.finditer(r'^theorem (\w+)\b.*?(?=^theorem |^end )',actual,re.M|re.S)}
assert set(parts)=={'check_hQR','check_hQS','check_hRad','check_hDonor','check_hD'}
defs[B+'ActualInverses0330']={k:parts[k] for k in ('check_hQS','check_hD')}
defs[B+'ActualRadialPair0330']={k:parts[k] for k in ('check_hQR','check_hRad')}
defs[B+'ActualDonor0330']={'check_hDonor':parts['check_hDonor']}
table={}
for p in sorted(W.glob(B+'C*.lean')):
 for n in re.findall(r'^theorem (\w+)',p.read_text(),re.M):table[n]=p.stem
for m,d in defs.items():
 for n in d:
  assert n not in table,(n,m)
  table[n]=m
for m,d in defs.items():
 body='\n'.join(d.values())
 deps=sorted({table[n] for n in set(re.findall(r'\b[A-Za-z_]\w*\b',body))&table.keys()}-{m})
 imp=['Packed5FactoredSound',B+'Data',*deps]
 if m.endswith('PhysicalDonorReadback0330'):imp.append('Packed5SparseDonor')
 if m.startswith(B+'Actual'):imp.append(B+'Config')
 out(m,''.join('import '+n+'\n' for n in dict.fromkeys(imp))+opts+body+end)
out(B+'VQR',''.join('import '+B+n+'0330\n' for n in ('ActualInverses','ActualRadialPair','ActualDonor')))
for name in ('VG','VHG','VHS','VOwn'):
 s=(P/(B+name+'.lean')).read_text(); body=s[s.index(ns):]
 deps=sorted({table[n] for n in set(re.findall(r'\b[A-Za-z_]\w*\b',body))&table.keys()})
 out(B+name,f'import {B}Config\nimport Mathlib.Tactic.FinCases\n'+''.join('import '+n+'\n' for n in deps)+body)
print('No verification; preserved',sum(len(d) for d in defs.values()),'original symbolic declarations in',len(defs),'staged modules; C43',len(decls),'original declarations',len(mods),'parts')
