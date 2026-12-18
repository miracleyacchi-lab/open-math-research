#!/usr/bin/env python3
"""Bundle one six-stage proof; avoid duplicated raw receipt rows."""
import re,sys
from pathlib import Path
src,out,g=Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3])
a,b,c=map(int,sys.argv[4:7])
share='--share-raw' in sys.argv[7:]
assert 0<=g<a
fmt=f'A{a}B{b}C{c}'
mods=[f'PairedInput{fmt}R{g}',f'PairedInput{fmt}RawR{g}',f'Pilot{fmt}R{g}Bank',*(f'PairedCatalogInput{fmt}{i}R{g}' for i in ('Middle','Tags','Receiver'))]
bodies=[(src/(m+'.lean')).read_text() for m in mods]
if share:
 bankns=f'RectangularH3.SmallWide.Split186.Pilot{a}_{b}_{c}_R{g}'
 rawns=f'RectangularH3.SmallWide.Paired186.Input{fmt}.R{g}'
 raw=re.search(r'^def rawLabels .*?(?=^def thirdLabels)',bodies[0],re.M|re.S)[0].strip()
 dup=re.search(r'^def rawRow .*?(?=^def donorMass)',bodies[2],re.M|re.S)[0].strip()
 assert raw.replace('def rawLabels ','def rawRow ',1)==dup
 n=int(re.match(r'def rawLabels \(i : Fin (\d+)\)',raw)[1])
 bodies[2]=bodies[2].replace(dup,f'def rawRow (i : Fin {n}) : List (Option ℕ) := {rawns}.rawLabels i',1)
 a=re.search(r'^def seat \(i : Fin (\d+)\) : ℕ := \(#\[([^]]*)\]',bodies[2],re.M)
 b=re.search(r'^def bankSeat \(i : Fin (\d+)\) : Fin (\d+) := \(#\[([^]]*)\].*$',bodies[3],re.M)
 assert (a[1],n,a[2])==(b[1],int(b[2]),b[3])
 assert all(0<=int(x)<n for x in a[2].split(','))
 bodies[3]=bodies[3].replace(b[0],f'def bankSeat (i : Fin {a[1]}) : Fin {n} := ⟨{bankns}.seat i % {n},Nat.mod_lt _ (by decide : 0 < {n})⟩')
 bodies[4],count=re.subn(r'(?ms)^  rw \[← htag\]\n  have hrows : .*?^  exact hrows$', '  exact htag.symm',bodies[4])
 assert count==1
 bodies[4],count=re.subn(r'(?ms)^  have hj : (.*?) := by\n    have hlen : .*?^    rw \[hlen\]; exact j.isLt$',r'  have hj : \1 := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm',bodies[4])
 assert count==1
heads=[];chunks=[]
for s in bodies:
 lines=s.splitlines()
 for l in lines:
  if l.startswith('import ') and l.split()[1] not in mods and l not in heads: heads.append(l)
 chunks.append('\n'.join(l for l in lines if not l.startswith('import ')))
(out/f'PairedCatalogBundle{fmt}R{g}.lean').write_text('\n'.join(heads)+'\n\n'+'\n\n'.join(chunks)+'\n')
