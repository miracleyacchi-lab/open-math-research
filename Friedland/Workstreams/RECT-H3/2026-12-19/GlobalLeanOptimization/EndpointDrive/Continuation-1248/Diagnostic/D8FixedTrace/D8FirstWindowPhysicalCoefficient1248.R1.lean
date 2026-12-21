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
private def v0 : Vars0 := .inr (⟨0,by decide⟩,0)
private noncomputable def probe0 (w : Vars0) : F := by
  classical
  exact if w=v0 then 1 else 0

private theorem probe_read (i : Fin 375) (p : U) :
    bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
      (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0) probe0 i p =
      if i=0 then archiveFresh1248 0 p 0 else 0 := by
  classical
  rw [bandPreRead1104, dif_neg (by simpa [cap,case3aD8Cap1104] using Nat.not_lt_zero i.val)]
  split
  · by_cases h : i=0
    · subst i
      simp [Matrix.mulVec, dotProduct, probe0, v0, mul_ite]
    · simp [Matrix.mulVec, dotProduct, probe0, v0, h]
  · rename_i hi
    have h : i≠0 := by intro eq; subst i; exact hi (by decide)
    simp [h]

private theorem weight0_read :
    case3aD8WindowWeight1104 0 0 = (1 + bandPmPow1139 16 21414 % 1008 : ℕ) := by
  unfold case3aD8WindowWeight1104
  rw [if_pos (by decide), case3aD8_bandWeight_fast1139] <;> rfl

theorem firstWindow_phys_coefficient_5_0_1248 :
    case3aD8Test1104 pairBasis 0
      (bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
        (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0) probe0) 5 =
    (990 : F) := by
  have hj (k : U) :
      (∑ i : Fin 375, case3aD8WindowWeight1104 0 i *
        bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
          (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0)
          probe0 i k) = case3aD8WindowWeight1104 0 0 * archiveFresh1248 0 k 0 := by
    simp [probe_read, mul_ite]
  unfold case3aD8Test1104
  rw [dif_pos (by decide : 0 < 62)]
  change (case3aD8C1104 pairBasis (⟨375,by decide⟩ : Fin case3aD8Input1104.r)).mulVec
    (fun k => ∑ i : Fin 375, case3aD8WindowWeight1104 0 i *
        bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
          (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0)
          probe0 i k) 5 = _
  simp only [Matrix.mulVec, dotProduct, hj, firstWindow_physical_C_row5_1248, weight0_read] <;> decide +kernel

#print axioms firstWindow_phys_coefficient_5_0_1248
end RectangularH3.LowDeficit.BAND.D8Terminal
