from pathlib import Path
import sys,json,re
w=Path(sys.argv[1]); d=json.loads((w/'generated/poles.json').read_text())['reserve']
S=(w/'src/Poles_ReserveArrays.lean').read_text()
prefix,body=S.split('namespace RectH3.Generated.Poles_Reserve\n',1)
body=body.rsplit('end RectH3.Generated.Poles_Reserve',1)[0].replace('open Matrix\n','')
parts=re.split(r'(?=^def (?:aug[0-5]Added|batch[0-1]M)\b)',body,flags=re.M)
ns='namespace RectH3.Generated.Poles_Reserve\nopen Matrix\n'
mods=['PolesPackedRadialData']+[f'PolesPackedAug{i}Data' for i in range(6)]+['PolesPackedBatch0Data','PolesPackedBatch1Data']
assert len(mods)==len(parts)
orig=[[x*y for x in xx for y in yy] for xx,yy in d['products']]
jobs=[]
def write(module,s):
 (w/'src'/(module+'.lean')).write_text(s)
def arr(xs):return '#['+','.join(map(str,xs))+']'
for i,(m,p) in enumerate(zip(mods,parts)):
 deps=[] if i==0 else [mods[0]] if i<7 else mods[1+3*(i-7):4+3*(i-7)]
 if i<7:
  rank='radial' if i==0 else f'aug{i-1}'
  A=orig if i==0 else orig+[[int(j==k) for j in range(48)] for k in d['augmented'][i-1]['addedCoordinateIndices']]
  Z=d['radial'] if i==0 else d['augmented'][i-1]; cert=Z['rankCert']
  # Retain exact bounds/direct free-coordinate proofs; replace expensive
  # product proofs with independent packed certificate modules.
  p=re.sub(r'^theorem (\w+(?:RankCheck|Annihilate))[^\n]*\n  decide \+kernel\n\n','',p,flags=re.M)
 else:
  k=i-7; rank=f'batch{k}'; cert=d['batchCerts'][k];
  A=[row for a in d['augmented'][k*3:(k+1)*3] for row in a['quotient']]
  p=re.sub(r'^theorem (\w+Check)[^\n]*\n  decide \+kernel\n\n','',p,flags=re.M)
 write(m,''.join(f'import {j}\n' for j in deps)+prefix+ns+p+'end RectH3.Generated.Poles_Reserve\n')
 jobs.append(m)
 ar=[[v%1009 for v in row] for row in A]; mat=[[ar[r][j] for j in cert['selectedCols']] for r in cert['selectedRows']]
 inv=cert['inverse']; n=cert['rank']; assert n<=42
 carry=[(sum(inv[i][k]*mat[k][j] for k in range(n))-int(i==j))//1009 for i in range(n) for j in range(n)]
 rows=[sum(v*(2**32)**j for j,v in enumerate(row)) for row in mat]
 opname=('reserveRadial' if i==0 else f'{rank}A')+'.map (Int.castRingHom (ZMod 1009))' if i<7 else rank+'M'
 pfx=rank if i>=7 else rank+'Rank'
 job=m.replace('Data','Rank')
 write(job,f'''import FiveCorePackedSquare
import {m}
import Mathlib.Tactic.FinCases
{ns}
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
def {rank}ExactMinor : Matrix (Fin {n}) (Fin {n}) (ZMod 1009) :=
  ({opname}).submatrix {pfx}Rows {pfx}Cols
def {rank}PackData : Array ℕ := {arr(rows)}
def {rank}CarryData : Array ℕ := {arr(carry)}
def {rank}Pack (i : Fin {n}) : ℕ := {rank}PackData.getD i.val 0
def {rank}Carry (i j : Fin {n}) : ℕ := {rank}CarryData.getD (i.val*{n}+j.val) 0
set_option maxRecDepth 20000
set_option maxHeartbeats 25000000
theorem {pfx}Check : {pfx}Inv * {rank}ExactMinor = 1 := by
  apply exact_inverse_of_packed_rows (by decide) {rank}ExactMinor {pfx}Inv {rank}Pack {rank}Carry
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
#print axioms {pfx}Check
end RectH3.Generated.Poles_Reserve
''')
 jobs.append(job)
(w/'logs/POLES-RESERVE-PACKED.order').write_text('\n'.join(jobs)+'\n')
