import SmallWideCoreCrossData150
import Mathlib.Tactic.FinCases

namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
noncomputable section
local instance : Fact (1 < (1009 : ℕ)) := ⟨by decide⟩

abbrev coreColumn150 := (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)

def coreCrossCoeff150 : Matrix (Fin 21) (Fin 18) ℤ :=
  fun i t =>
    let (l,d) := coreColumn150.symm t
    if h : i.val < 9 then
      let a : Fin 9 := ⟨6+i.val/3,by omega⟩
      if d.val = i.val % 3 then Xsource150 l a * Ysource150 l else 0
    else if h : i.val < 15 then
      let a : Fin 9 := ⟨i.val-9,by omega⟩
      (Xsource150 l a * Ysource150 l) * Ftarget150 a d
    else if l.val = i.val - 15 then
      ∑ a, Xsource150 l a * Ftarget150 a d
    else 0

def invCrossMatrix150 : Matrix (Fin 21) (Fin 18) (ZMod 1009) := CoefficientInv150

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem coreCross_mod_certificate150 :
    coreCrossCoeff150ᵀ.map (Int.castRingHom (ZMod 1009)) *
      invCrossMatrix150 = 1 := by
  ext i j
  revert j
  fin_cases i <;> decide

theorem coreCross_injective150 :
    Function.Injective (coreCrossCoeff150.map (Int.castRingHom ℂ)).mulVec := by
  have hs := RectangularH3.int_matrix_surjective_of_mod_rightInverse
    (F := ℂ) coreCrossCoeff150ᵀ invCrossMatrix150 coreCross_mod_certificate150
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have ht := congrArg Matrix.transpose hB
  rw [Matrix.transpose_mul,Matrix.transpose_one] at ht
  change (Bᵀ * (coreCrossCoeff150.map (Int.castRingHom ℂ))) = 1 at ht
  intro u v he
  have hh := congrArg (fun f => Bᵀ.mulVec f) he
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,ht,Matrix.one_mulVec,Matrix.one_mulVec] at hh
  exact hh

#print axioms coreCross_mod_certificate150
#print axioms coreCross_injective150
end
end RectangularH3.FortyEight.SmallWide
