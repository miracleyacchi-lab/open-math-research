import re, hashlib
from pathlib import Path
import sys
root=Path(sys.argv[1]); out=Path(sys.argv[2])
d=root/'h3-band-window0/src'
Nsrc=next((root/'h3-durable-restart/sealed').glob('BandPairKernelActualRow0-*/inputs/BandPairPilotKernelTables.lean'))
Wsrc=d/'BandWindow0PhysicalData.lean'
def data(p,k): return list(map(int,re.search(r'def '+k+r'\s*:[^\n]*?#\[([0-9,\s]+)\]',p.read_text())[1].split(',')))
N=sum([data(Nsrc,f'pairPilotNPart{i}') for i in range(22)],[])
X=data(Wsrc,'win0Xwords')
C=[sum(X[i]*N[(13*i+1)*34+j] for i in range(13))%1009 for j in range(34)]
assert C==data(Wsrc,'win0Cwords')[12*34:13*34]
head='''namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
'''
(out/'BandC12Words1331.lean').write_text('import BandWindow0PhysicalReadback\nimport Mathlib.Algebra.BigOperators.Fin\n'+head+
f'def c12Words1331 (j : Fin 34) : Nat := (#\u005b{",".join(map(str,C))}\u005d : Array Nat).getD j.val 0\nend RectangularH3.LowDeficit.BAND\n')
for g in range(9):
 lo=4*g; w=min(4,34-lo); lbl=f'c12_tile{g}_1331'
 (out/f'BandC12Tile{g}1331.lean').write_text('import BandC12Words1331\n'+head+f'''
theorem {lbl} (j : Fin {w}) :
    win0CRead 12 (⟨{lo}+j.val,by omega⟩ : Fin 34) =
      (c12Words1331 ⟨{lo}+j.val,by omega⟩ : ZMod 1009) := by
  have h : win0ArmIndex (12 : Fin 24) = Sum.inr ⟨(1 : Fin 13), by decide⟩ := rfl
  unfold win0CRead win0CSmallForm
  rw [h]
  change (∑ i : Fin 13, win0XSmall i * pairPilotN (i,1) ⟨{lo}+j.val,by omega⟩) = _
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  fin_cases j <;> rfl
#print axioms {lbl}
end RectangularH3.LowDeficit.BAND
''')
s='\n'.join(f'import BandC12Tile{g}1331' for g in range(9))+'\n'+head
s+='''theorem c12_actual_words1331 (j : Fin 34) :
  win0CRead 12 j = (c12Words1331 j : ZMod 1009) := by
  fin_cases j
'''+''.join(f'  · exact c12_tile{i//4}_1331 {i%4}\n' for i in range(34))+'''#print axioms c12_actual_words1331
end RectangularH3.LowDeficit.BAND
'''
(out/'BandC12Join1331.lean').write_text(s)
for f in (Nsrc,Wsrc): print(hashlib.sha256(f.read_bytes()).hexdigest(),f)
