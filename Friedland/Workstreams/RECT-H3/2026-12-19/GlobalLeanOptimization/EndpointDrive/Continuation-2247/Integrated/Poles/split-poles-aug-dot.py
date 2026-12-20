"""Cut the previously unsuccessful 42-summand natural-number dot checks.
Readback, bounds, pivot and accepted chunk modules are kept unchanged."""
import sys,json
from pathlib import Path
w=Path(sys.argv[1]);d=json.loads((w/'generated/poles.json').read_text())['reserve']
B=2**32
org=[[x*y for x in xx for y in yy] for xx,yy in d['products']]
for ii in map(int,sys.argv[2:]):
 t='Aug'+str(ii); nm=t.lower(); z=d['augmented'][ii]; cert=z['rankCert']
 A=org+[[int(j==k) for j in range(48)] for k in z['addedCoordinateIndices']]
 mat=[[A[r][c]%1009 for c in cert['selectedCols']] for r in cert['selectedRows']]
 assert cert['rank']==42
 inv=cert['inverse']; packs=[sum(v*B**c for c,v in enumerate(row)) for row in mat]
 for start in range(0,42,4):
  suf=f'{start:02d}'; M=f'PolesPacked{t}RankChunk{suf}'; p=w/'src'/(M+'.lean')
  if (w/'logs'/(M+'.accepted')).is_file():continue
  s=p.read_text()
  if 'PolesSixBySeven' in s:continue
  n=min(4,42-start); pref=nm+'Partial'+suf
  data=[sum(inv[i][k]*packs[k] for k in range(7*j,7*j+7)) for i in range(start,start+n) for j in range(6)]
  defs=f'''def {pref}Data : Array ℕ := #[{','.join(map(str,data))}]
def {pref} (r : Fin {n}) (q : Fin 6) : ℕ := {pref}Data.getD (6*r.val+q.val) 0
theorem {pref}Eq (i : Fin {n}) (q : Fin 6) :
    (∑ j : Fin 7, ({nm}RankInv ({nm}Row{suf} i) (sixBySeven q j)).val *
                  {nm}Pack (sixBySeven q j)) = {pref} i q := by
  fin_cases i <;> fin_cases q <;> decide +kernel
#print axioms {pref}Eq
'''
  a=s.index('theorem '+nm+'Check2_'+suf+' '); b=s.index('#print axioms '+nm+'Check2_'+suf,a)
  th=s[a:b].replace('  fin_cases i <;> decide +kernel',f'  rw [sum_six_by_seven, Finset.sum_congr rfl (fun q _ => {pref}Eq i q)]\n  fin_cases i <;> decide +kernel')
  p.write_text('import PolesSixBySeven\n'+s[:a]+defs+th+s[b:])
