import SmallWideCorePilotData157

namespace RectangularH3.FortyEight.SmallWide.Pilot157
open Matrix
open RectangularH3.SmallWide.RepChart153
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem checkedPivot : (pivotLeft (target.map (Int.castRingHom (ZMod 1009))) ep).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_right_inverse (B := pivotInv)
  have h : ∀ i j, ((pivotLeft (target.map (Int.castRingHom (ZMod 1009))) ep)*pivotInv) i j =
      (1 : Matrix (Fin 11) (Fin 11) (ZMod 1009)) i j := by
    intro i
    fin_cases i <;> decide
  exact funext fun i => funext fun j => h i j

theorem checkedF : target.map (Int.castRingHom (ZMod 1009)) * fmod = 0 := by
  have h : ∀ i j, (target.map (Int.castRingHom (ZMod 1009)) * fmod) i j = 0 := by decide
  exact funext fun i => funext fun j => h i j

theorem checkedJ : ∀ v ∈ LinearMap.ker U.mulVecLin, ∃ u, JM.mulVec u = v := by
  apply kernel_from_modular_frame157 U JM
  · decide
  · apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    refine ⟨uInv,?_⟩
    have h : ∀ i j, (U*uInv) i j = (1 : Matrix _ _ (ZMod 1009)) i j := by
      intro i
      fin_cases i <;> decide
    exact funext fun i => funext fun j => h i j
  · apply injective_of_modular_minor_inverse157 JM (r := (fun i : Fin 3 => ![3, 4, 5] i)) (B := 1)
    rw [Matrix.one_mul]
    have h : ∀ i j, (JM.submatrix (fun x : Fin 3 => ![3, 4, 5] x) id) i j =
        (1 : Matrix _ _ (ZMod 1009)) i j := by
      intro i
      fin_cases i <;> decide
    exact funext fun i => funext fun j => h i j
  · have h : ∀ i j, (U*JM) i j = 0 := by decide
    exact funext fun i => funext fun j => h i j


end
end RectangularH3.FortyEight.SmallWide.Pilot157
