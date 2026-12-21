import re,sys,hashlib
from pathlib import Path
root,out=map(Path,sys.argv[1:3])
K=root/'h3-band-window0/src/BandWindow0PhysicalData.lean'
R=next((root/'h3-durable-restart/sealed').glob('BandActualFront-*/inputs/BandRawCoordinates.lean'))
def arr(x): return '#['+','.join(map(str,x))+']'
ks=list(map(int,re.search(r'def win0Kwords0\s*:[^\n]*?#\[([0-9,\s]+)\]',K.read_text())[1].split(',')))
st=1; y=[]
for i in range(24):
 st=st*48271%2147483647
 if i>=12:y.append(st%1009)
y=[1]+y
offset=int(sys.argv[3])
assert offset in (0,1)
lo=8+13*offset
u=ks[10*lo:10*(lo+13)]; raw=[sum(y[i]*u[i*10+j] for i in range(13)) for j in range(10)]
assert all(x%1009==0 for x in raw)
s='''import BandSlice0PhysicalTail1353
import G29PackedProductRow
import Mathlib.Algebra.BigOperators.Fin

namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
private def c (i : Fin 13) : Nat := (CCC : Array Nat).getD i.val 0
private def u (i : Fin 13) (j : Fin 10) : Nat := (UUU : Array Nat).getD (i.val*10+j.val) 0
private def q (j : Fin 10) : Nat := (QQQ : Array Nat).getD j.val 0
private def r (_ : Fin 10) : Nat := 0
private theorem c_actual (i : Fin 13) : win0SliceY 0 i = (c i : ZMod 1009) := by fin_cases i <;> rfl
private theorem u_actual (i : Fin 13) (j : Fin 10) :
    win0K 0 (win0PairFreeArm OFF i) j = (u i j : ZMod 1009) := by
  fin_cases i <;> fin_cases j <;> rfl
private theorem hcheck :
    (∑ i : Fin 13, c i * pack (2^26) (List.ofFn (u i))) =
      pack (2^26) (List.ofFn r) + 1009 * pack (2^26) (List.ofFn q) := by
  rw [← List.sum_ofFn]
  decide +kernel

/-- Actual initial-slice row annihilation, using the localized physical free
interval and the existing modular packing checker. -/
theorem initial_slice0_physical_AN_rowROW_1353 (j : Fin 10) :
    (win0SlicePhysical 0 * win0K 0) ROW j = 0 := by
  have hc : ∀ i, c i < 1009 := by decide +kernel
  have hu : ∀ i j, u i j < 1009 := by decide +kernel
  have hr : ∀ j, r j < 1009 := by decide +kernel
  have hq : ∀ j, r j + 1009*q j < 2^26 := by decide +kernel
  have hb (j : Fin 10) : (∑ i : Fin 13, c i * u i j) < 2^26 := by
    calc
      _ ≤ ∑ _i : Fin 13, 1009*1009 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt (hc i)) (Nat.le_of_lt (hu i j))
      _ < _ := by simp
  rw [win0_slice_matrix_explicit,Matrix.mul_apply]
  change (∑ f : Fin 34, win0CSmallForm (win0SliceX 0) (win0SliceY 0) pairPilotN
    (⟨10+(OFF : Fin 2).val,by decide⟩ : Fin 24) f * win0K 0 f j) = 0
  simp_rw [band_pureC_tail_arm,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [c_actual,u_actual]
  exact zmod_product_row_of_exact_pack (B:=2^26) (p:=1009) (by decide)
    c u r q hb hr hq hcheck j
#print axioms initial_slice0_physical_AN_rowROW_1353
end RectangularH3.LowDeficit.BAND
'''
for k,v in [('CCC',arr(y)),('UUU',arr(u)),('QQQ',arr([x//1009 for x in raw])),('OFF',str(offset)),('ROW',str(10+offset))]: s=s.replace(k,v)
(out/f'BandSlice0PhysicalANRow{10+offset}1353.lean').write_text(s)
for p in (K,R): print(hashlib.sha256(p.read_bytes()).hexdigest(),p)
