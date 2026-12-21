from pathlib import Path
import re,sys,hashlib
root=Path(sys.argv[1]); out=Path(sys.argv[2])
K=next((root/'h3-durable-restart/sealed').glob('BandPairKernelActualRow0-*/inputs/BandPairPilotKernelTables.lean'))
A=root/'h3-band-window0/src/BandWindow0InitialSliceData.lean'
R=next((root/'h3-durable-restart/sealed').glob('BandActualFront-*/inputs/BandRawCoordinates.lean'))
def data(p,k): return list(map(int,re.search(r'def '+k+r'\s*:[^\n]*?#\[([0-9,\s]+)\]',p.read_text())[1].split(',')))
N=sum([data(K,f'pairPilotNPart{i}') for i in range(22)],[])
st=1; y=[]
for i in range(24):
 st=st*48271%2147483647
 if i>=12:y.append(st%1009)
y=[1]+y
w=4
u=[[N[(39+i)*34+j] for j in range(w)] for i in range(13)]
a=data(A,'sliceAWords0')[68:68+w]
raw=[sum(y[i]*u[i][j] for i in range(13)) for j in range(w)]
assert [x%1009 for x in raw]==a
def arr(seq): return '#['+','.join(map(str,seq))+']'
s='''import BandWindow0InitialSliceData
import G29PackedProductRow
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
private def c (i : Fin 13) : Nat := (CCC : Array Nat).getD i.val 0
private def u (i : Fin 13) (j : Fin 4) : Nat := (UUU : Array Nat).getD (4*i.val+j.val) 0
private def r (j : Fin 4) : Nat := (RRR : Array Nat).getD j.val 0
private def q (j : Fin 4) : Nat := (QQQ : Array Nat).getD j.val 0
private def cols (j : Fin 4) : Fin 34 := Fin.castLE (by decide) j
private theorem hc (i : Fin 13) : win0SliceY 0 i = (c i : ZMod 1009) := by
  fin_cases i <;> rfl
private theorem hu (i : Fin 13) (j : Fin 4) :
    pairPilotN (3,i) (cols j) = (u i j : ZMod 1009) := by
  fin_cases i <;> fin_cases j <;> rfl
private theorem hpack :
    (∑ i : Fin 13, c i * pack (2^26) (List.ofFn (u i))) =
      pack (2^26) (List.ofFn r) + 1009 * pack (2^26) (List.ofFn q) := by
  rw [← List.sum_ofFn]; decide +kernel

/-- New physical A band for initial slice 0, retained row 2; AN and LA
are separate obligations and no hK completeness is inferred here. -/
theorem pilot_initial_slice0_row2_cols0to3_1331 (j : Fin 4) :
    win0SlicePhysical 0 2 (cols j) = win0SliceA 0 2 (cols j) := by
  have hcb : ∀ i, c i < 1009 := by decide +kernel
  have hub : ∀ i j, u i j < 1009 := by decide +kernel
  have hr : ∀ j, r j < 1009 := by decide +kernel
  have hq : ∀ j, r j + 1009 * q j < 2^26 := by decide +kernel
  have hraw (j : Fin 4) : (∑ i : Fin 13, c i * u i j) < 2^26 := by
    calc
      _ ≤ ∑ _i : Fin 13, 1009 * 1009 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt (hcb i)) (Nat.le_of_lt (hub i j))
      _ < _ := by simp
  have harm : win0ArmIndex (2 : Fin 24) = Sum.inl ⟨(3 : Fin 13),by decide⟩ := rfl
  rw [win0_slice_matrix_explicit,win0CSmallForm,harm]
  change (∑ i : Fin 13, win0SliceY 0 i * pairPilotN (3,i) (cols j)) = _
  simp only [hc,hu]
  calc
    _ = (r j : ZMod 1009) :=
      zmod_product_row_of_exact_pack (B:=2^26) (p:=1009) (by decide) c u r q hraw hr hq hpack j
    _ = win0SliceA 0 2 (cols j) := by fin_cases j <;> rfl
#print axioms pilot_initial_slice0_row2_cols0to3_1331
end RectangularH3.LowDeficit.BAND
'''
for k,v in [('CCC',y),('UUU',sum(u,[])),('RRR',a),('QQQ',[x//1009 for x in raw])]:s=s.replace(k,arr(v))
(out/'BandSlice0Row2Actual1331.lean').write_text(s)
for f in (K,A,R): print(hashlib.sha256(f.read_bytes()).hexdigest(),f)
