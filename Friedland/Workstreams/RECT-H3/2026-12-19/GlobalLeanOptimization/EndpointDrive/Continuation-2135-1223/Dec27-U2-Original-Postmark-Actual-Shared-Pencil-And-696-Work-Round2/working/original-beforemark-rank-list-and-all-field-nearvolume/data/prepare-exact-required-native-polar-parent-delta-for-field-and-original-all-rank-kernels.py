from pathlib import Path as P
import hashlib,re,sys
p=P(__file__).resolve().parent;r=p.parent;s=p/'selected';q=p/'actual-clipped-14319'
paths=[s,q,p/'true-twelve-originals',p/'cold-joint',r/'u3-1227/cold-bank89',r/'u3-1227/cold-eleven89',r/'u4-1227/true1037-current-cold/objects']+[P(x) for x in (r/'u4-1227/officialad63b391.physical.path').read_text().strip().split(':')]
sources=[p/'root-parent-sources',p/'original-physical-transport-2621',p/'joint-chart-no-private-r2']
rec={}
for line in (p/'root-parents-provenance.tsv').read_text().splitlines():
 archive,sha,name,h=line.split('\t')[:4];rec.setdefault(P(name).name,set()).add(h)
todo=['U2EveryNativePolarAtOneActualOriginalPointHasTheSameTrueDimensionAndIsExactlyTheColumnSpaceOfItsFixedGlobalPolynomialMatrixDec25','HighJointAdjugateChart2227'];seen=set();rows=[]
while todo:
 m=todo.pop();ifile=m+'.olean'
 if m in seen or m.split('.')[0]in ['Mathlib','Lean','Init','Aesop','Qq','Batteries','Std']:continue
 seen.add(m)
 if any((z/ifile).is_file()for z in paths):continue
 f=p/'root-parent-objects'/ifile
 if not f.is_file():rows.append('missing '+m);continue
 h=hashlib.sha256(f.read_bytes()).hexdigest();assert h in rec[f.name]
 d=s/f.name;assert not d.exists();d.write_bytes(f.read_bytes());rows.append('original '+m+' '+h)
 src=next((d/(m+'.lean') for d in sources if (d/(m+'.lean')).is_file()),None)
 if src:
  todo.extend(re.findall(r'^(?:public |meta |private )*import ([\w.]+)',src.read_text(),re.M))
 else:rows.append('header-only '+m)
(p/'extra-fixed-native-polar-parents-for-true-original-rank-configuration.txt').write_text('\n'.join(rows)+'\n')
print('\n'.join(rows))
