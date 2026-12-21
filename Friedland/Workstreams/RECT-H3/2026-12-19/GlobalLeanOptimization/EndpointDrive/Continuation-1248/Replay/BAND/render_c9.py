import hashlib
import re
import sys
from pathlib import Path
ns, ys, out = map(Path,sys.argv[1:4])
def raw(s,k):
    return list(map(int,re.search(fr'def {k}\s*:[^\n]*?#\[([0-9,\s]+)\]',s)[1].split(',')))
N=sum([raw(ns.read_text(),f'pairPilotNPart{i}') for i in range(22)],[])
Y=raw(ys.read_text(),'win0Ywords')
assert len(N)==169*34 and len(Y)==13
C=[sum(Y[j]*N[(130+j)*34+f] for j in range(13))%1009 for f in range(34)]
out.write_text('''import BandPilotWindow0Row9Sparse1226
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def win0C9Tape1248 (j : Fin 34) : ZMod 1009 :=
  ((#[TAPE] : Array Nat).getD j.val 0 : Nat)

theorem win0_C9_actual_tape1248 (j : Fin 34) :
    win0CRead 9 j = win0C9Tape1248 j := by
  rw [win0_C9_sparse1226]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases j <;> rfl

#print axioms win0_C9_actual_tape1248
end RectangularH3.LowDeficit.BAND
'''.replace('TAPE',','.join(map(str,C))),encoding='utf-8')
for p in (ns,ys,out): print(hashlib.sha256(p.read_bytes()).hexdigest(),p)
