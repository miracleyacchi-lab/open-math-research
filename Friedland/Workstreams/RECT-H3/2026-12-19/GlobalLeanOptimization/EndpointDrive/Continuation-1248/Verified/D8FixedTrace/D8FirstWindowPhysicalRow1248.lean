import D8FixedTraceEndpoint1248
import D8FirstWindowCRow1248
import BandD8FastWeights1139

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix D8WidePair1139
open scoped Matrix BigOperators
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private abbrev cap := case3aD8Cap1104
private abbrev Vars0 := windowVars (c := 375) (f := 8) cap archiveDim1248 0
def firstSlice1248 (s : Fin 7) : Fin 375 := Fin.castLE (by decide : 7 ≤ 375) s
private theorem firstSlice_lt1248 (s : Fin 7) : (firstSlice1248 s).val < cap 1 := s.isLt
def firstVar1248 (s : Fin 7) (f : E) : Vars0 :=
  .inr (⟨firstSlice1248 s,Nat.zero_le _,firstSlice_lt1248 s⟩,f)
noncomputable def firstProbe1248 (s : Fin 7) (f : E) (w : Vars0) : F := by
  classical
  exact if w=firstVar1248 s f then 1 else 0

def weightFirstWindow1248 (s : Fin 7) : Nat := (#[832,350,42,42,368,138,258] : Array Nat)[s.val]!
def savedFirstWindow5_1248 (s : Fin 7) (f : E) : Nat := (#[990,250,913,704,407,208,643,145,87,84,325,491,44,961,189,654,436,385,699,137,37,544,384,679,43,141,146,767,203,671,904,933,260,478,847,67,744,61,940,159,378,573,804,414,944,153,940,1005,809,636,59,92,740,841,526,632] : Array Nat)[8*s.val+f.val]!


private theorem probe_read (s : Fin 7) (f : E) (i : Fin 375) (p : U) :
    bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
      (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0)
      (firstProbe1248 s f) i p =
      if i=firstSlice1248 s then archiveFresh1248 (firstSlice1248 s) p f else 0 := by
  classical
  rw [bandPreRead1104, dif_neg (by simp [cap,case3aD8Cap1104])]
  split
  · by_cases h : i=firstSlice1248 s
    · subst i
      simp [Matrix.mulVec, dotProduct, firstProbe1248, firstVar1248, mul_ite]
    · simp [Matrix.mulVec, dotProduct, firstProbe1248, firstVar1248, h]
  · rename_i hi
    have h : i≠firstSlice1248 s := by intro eq; subst i; exact hi (firstSlice_lt1248 s)
    simp [h]

private theorem weight0_read (s : Fin 7) :
    case3aD8WindowWeight1104 0 (firstSlice1248 s) = (weightFirstWindow1248 s : F) := by
  unfold case3aD8WindowWeight1104
  rw [if_pos ⟨Nat.zero_le _, firstSlice_lt1248 s⟩, case3aD8_bandWeight_fast1139]
  fin_cases s <;> decide +kernel

private theorem coefficientCheck (s : Fin 7) (f : E) :
    (∑ k : U, (row375_1248 k : F) *
        ((weightFirstWindow1248 s : F) * archiveFresh1248 (firstSlice1248 s) k f)) =
      (savedFirstWindow5_1248 s f : F) := by
  fin_cases s <;> fin_cases f <;> decide +kernel

/-- All 56 inputs of the archived fifth zero-based row, evaluated at the
actual first-window basis probes. No claim for the other 48 equations. -/
theorem firstWindow_phys_row5_1248 (s : Fin 7) (f : E) :
    case3aD8Test1104 pairBasis 0
      (bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
        (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0)
        (firstProbe1248 s f)) 5 =
    (savedFirstWindow5_1248 s f : F) := by
  have hj (k : U) :
      (∑ i : Fin 375, case3aD8WindowWeight1104 0 i *
        bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
          (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0)
          (firstProbe1248 s f) i k) =
      case3aD8WindowWeight1104 0 (firstSlice1248 s) *
        archiveFresh1248 (firstSlice1248 s) k f := by
    simp [probe_read, mul_ite]
  unfold case3aD8Test1104
  rw [dif_pos (by decide : 0 < 62)]
  change (case3aD8C1104 pairBasis (⟨375,by decide⟩ : Fin case3aD8Input1104.r)).mulVec
    (fun k => ∑ i : Fin 375, case3aD8WindowWeight1104 0 i *
        bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
          (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0)
          (firstProbe1248 s f) i k) 5 = _
  simpa only [Matrix.mulVec, dotProduct, hj, firstWindow_physical_C_row5_1248, weight0_read]
    using coefficientCheck s f

#print axioms firstWindow_phys_row5_1248
end RectangularH3.LowDeficit.BAND.D8Terminal
