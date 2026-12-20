import sys,re,json
from pathlib import Path
w=Path(sys.argv[1]);cases=json.loads((w/'generated/fivecore.json').read_text()); B=2**32
for key in sys.argv[2:]:
 d=cases[key]; c=d['cotangentCert']; a=[d['scaledModMatrix'][j] for j in c['selectedRows']]
 packs=[sum(v*B**k for k,v in enumerate(row)) for row in a]
 for x in (24,28,32):
  p=w/'src'/f'FiveCore_{key}PackedChunk{x:02d}.lean'
  if (w/'logs'/(p.stem+'.accepted')).is_file():continue
  s=p.read_text()
  if 'FiveCoreFiveBySeven' in s:continue
  l=min(4,35-x); suf=f'{x:02d}'; data=[]
  for i in range(x,x+l):
   for q in range(5):data.append(sum(c['inverse'][i][j]*packs[j] for j in range(7*q,7*q+7)))
  atext=f'''def packedPartial{suf}Data : Array ℕ := #[{','.join(map(str,data))}]
def packedPartial{suf} (r : Fin {l}) (q : Fin 5) : ℕ :=
  packedPartial{suf}Data.getD (5*r.val+q.val) 0

theorem packedPartialEq{suf} (i : Fin {l}) (q : Fin 5) :
    (∑ j : Fin 7, (cotangentInv (row{suf} i) (fiveBySeven q j)).val *
                   sourcePacked (fiveBySeven q j)) = packedPartial{suf} i q := by
  fin_cases i <;> fin_cases q <;> decide +kernel

'''
  s='import FiveCoreFiveBySeven\n'+s
  i=s.index(f'theorem dot{suf} ')
  end=s.index(f'#print axioms dot{suf}',i)
  aa=s[i:end].replace('  fin_cases i <;> decide +kernel',f'''  rw [sum_five_by_seven, Finset.sum_congr rfl (fun q _ => packedPartialEq{suf} i q)]
  fin_cases i <;> decide +kernel''')
  p.write_text(s[:i]+atext+aa+s[end:])
