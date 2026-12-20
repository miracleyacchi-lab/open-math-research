from pathlib import Path
import re
p=Path('/tmp/h3-conn/src'); ll=Path('/tmp/h3-conn/logs')
def verified(m):
 return all((f:=ll/(m+x)).exists() and 'exit=0' in f.read_text() for x in ['.strict','.kernel'])
parts=[]
for f in ll.glob('G29OrdinaryFastFinal*N*.kernel'):
 m=f.stem
 if not verified(m):continue
 lo,n=map(int,re.fullmatch(r'G29OrdinaryFastFinal(\d+)N(\d+)',m).groups())
 assert 0<=lo<lo+n<=1103
 parts.append((lo,n,m,f'ordinary_physical_zero{lo}N{n}'))
has607=verified('G29Literal6070Final') and verified('G29Literal6071Final')
if has607:parts.append((607,1,'','zero607'))
parts.sort()
cov={i for lo,n,*_ in parts for i in range(lo,lo+n)}
print('distinct ordinary rows covered per side:',len(cov),'out of 1103')
if len(cov)!=1103: raise SystemExit(0)
imports='\n'.join('import '+m for _,_,m,_ in parts if m)
imports+='\nimport G29OrdinaryFastCover'
if has607:imports+='\nimport G29Literal6070Final\nimport G29Literal6071Final\nimport Mathlib.Tactic.FinCases'
lines=[imports,'''namespace RectangularH3.External.G29
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000''']
if has607:
 lines.append('''private theorem zero607 (k : Fin 2) (j : Fin 1) :
    OrdinaryZeroAt k ⟨607+j.val,by omega⟩ := by
  have hj : j=0 := Fin.eq_zero j
  subst j
  fin_cases k
  · exact ordinaryPhysical607_bank0
  · exact ordinaryPhysical607_bank1''')
lines.append('def allOrdinaryZeroRuns01 : List OrdinaryZeroRun := [\n  '+',\n  '.join(f'OrdinaryZeroRun.ofFin {lo} {n} (by decide) {t}' for lo,n,_,t in parts)+']')
lines.append('''theorem allOrdinaryZeroRuns01_cover : coverOrdinaryZero01 allOrdinaryZeroRuns01 = true := by
  decide +kernel

theorem both_ordinary_physical_kernels01 (k : Fin 2) :
    (ordinaryMatrix01 k).mulVec (ordinaryCandidate01 k) = 0 :=
  ordinaryCandidate_kernel_of_rows01 k
    (ordinary_zero_of_checked_runs allOrdinaryZeroRuns01 allOrdinaryZeroRuns01_cover k)
#print axioms both_ordinary_physical_kernels01
end
end RectangularH3.External.G29''')
(p/'G29OrdinaryAllVerified.lean').write_text('\n\n'.join(lines)+'\n')
