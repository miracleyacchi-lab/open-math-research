"""Generate typed dispatch for existing physical row receipts, not arithmetic."""
from pathlib import Path
import argparse,re
root=Path(__file__).resolve().parents[2]
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('first',type=int);p.add_argument('last',type=int)
a=p.parse_args()
entries=[]
for at in [root/'h3-publish-1624/D8Mixed',root/'h3-publish-1759/D8Mixed',root/'h3-publish-1828/D8Mixed',root/'h3-publish-1854/D8Mixed',root/'h3-publish-1920/D8Mixed',here]:
 for f in at.glob('D8SmallFold*Entry.lean'):
  if not (at/'log'/f'{f.stem}.accepted').is_file(): continue
  if f.name=='D8SmallFoldR0M0To121624Entry.lean':
   entries.append((0,1,'R0M0','d8_inverse_row0_mark0to12_1624',False,f.stem))
  elif m:=re.fullmatch(r'D8SmallFoldR(\d+)To(\d+)1624Entry',f.stem):
   lo,hi=map(int,m.groups());entries.append((lo,hi,f'R{lo}To{hi}',f'd8_inverse_rows{lo}to{hi}_1624',False,f.stem))
  elif m:=re.fullmatch(r'D8SmallFoldPrefixR(\d+)To(\d+)M(\d+)1828Entry',f.stem):
   lo,hi,piece=map(int,m.groups());entries.append((lo,hi,f'PrefixR{lo}To{hi}M{piece}',f'd8_inverse_required_rows{lo}to{hi}_1828',True,f.stem))
parts=[]
for i in range(a.first,a.last):
 hit=next(x for x in entries if x[0]<=i<x[1]);parts.append(hit)
deps=list(dict.fromkeys(x[-1] for x in parts))
out='import D8SmallActualRows2018\n'+''.join(f'import {m}\n' for m in deps)+'''
namespace RectangularH3.D8Coordinate.Small1552
open Gale Matrix
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
'''
for i,(lo,hi,ns,th,prefix,_) in zip(range(a.first,a.last),parts):
 r='' if i==0 else f' ({i-lo} : Fin {hi-lo})'
 out+=f'''private theorem row{i} : SmallRowReady2018 {i} := by
  refine ⟨fun l => ({ns}.leftRow{r} l : ZMod 1009), ?_⟩
  intro t k {'h' if prefix else '_'}
'''
 if prefix:
  out += f'  exact {th}{r} t k h\n\n'
 else:
  out += f'''  have hh := {th}{r} t k
  dsimp only at hh
  have he : (⟨0+t.val, by have := t.isLt; omega⟩ : Ot) = t := Fin.ext (Nat.zero_add _)
  refine (congrArg (fun q : Ot => ∑ l : Dt × Qt,
    ({ns}.leftRow{r} l : ZMod 1009) * donorReduced1522 L H pi eta l (q,k)) he.symm).trans ?_
  have hi : ({i} : Fin 96).val = {i} := by decide +kernel
  simpa only [Nat.zero_add, hi] using hh

'''
out+=f'''theorem smallRows{a.first}to{a.last}_2018 (i : Fin {a.last-a.first}) :
    SmallRowReady2018 ⟨{a.first} + i.val, by have := i.isLt; omega⟩ := by
  fin_cases i
'''
for i in range(a.first,a.last):
 out+=f'  · exact row{i}\n'
out+=f'#print axioms smallRows{a.first}to{a.last}_2018\nend RectangularH3.D8Coordinate.Small1552\n'
f=here/f'D8SmallRows{a.first}To{a.last}2018.lean'
if (here/'log'/f'{f.stem}.accepted').is_file():raise SystemExit('already accepted')
f.write_text(out)
