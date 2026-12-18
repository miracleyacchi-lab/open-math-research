import SmallWideCoreCrossChartData150
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module Submodule
noncomputable section
local instance : Fact (1 < (1009 : ℕ)) := ⟨by decide⟩

def sourceRadials150 : Matrix (Fin 6) (Fin 9) ℤ :=
  fun l i => Xsource150 l i * Ysource150 l

def targetRadials150 : Matrix (Fin 6) (Fin 9) ℤ :=
  fun l i => Xtarget150 l i * Ytarget150 l

def sourceQuotient150 : Matrix (Fin 3) (Fin 9) ℤ := fun d i => Fsource150 i d
def targetQuotient150 : Matrix (Fin 3) (Fin 9) ℤ := fun d i => Ftarget150 i d

theorem source_radials_surj150 :
    Function.Surjective (sourceRadials150.map (Int.castRingHom ℂ)).mulVec := by
  apply RectangularH3.int_matrix_surjective_of_mod_rightInverse _ SourceRadialInv150
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem target_radials_surj150 :
    Function.Surjective (targetRadials150.map (Int.castRingHom ℂ)).mulVec := by
  apply RectangularH3.int_matrix_surjective_of_mod_rightInverse _ TargetRadialInv150
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem source_quotient_surj150 :
    Function.Surjective (sourceQuotient150.map (Int.castRingHom ℂ)).mulVec := by
  apply RectangularH3.int_matrix_surjective_of_mod_rightInverse _ SourceQuotientInv150
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem target_quotient_surj150 :
    Function.Surjective (targetQuotient150.map (Int.castRingHom ℂ)).mulVec := by
  apply RectangularH3.int_matrix_surjective_of_mod_rightInverse _ TargetQuotientInv150
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem source_quotient_kills150 : sourceQuotient150 * sourceRadials150ᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem target_quotient_kills150 : targetQuotient150 * targetRadials150ᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem exact_core_chart150 (A : Matrix (Fin 6) (Fin 9) ℤ) (F : Matrix (Fin 3) (Fin 9) ℤ)
    (hA : Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec)
    (hF : Function.Surjective (F.map (Int.castRingHom ℂ)).mulVec)
    (hFA : F * Aᵀ = 0) :
    LinearIndependent ℂ (A.map (Int.castRingHom ℂ)).row ∧
    LinearMap.ker (F.map (Int.castRingHom ℂ)).mulVecLin =
      span ℂ (Set.range (A.map (Int.castRingHom ℂ)).row) := by
  let A' := A.map (Int.castRingHom ℂ)
  let F' := F.map (Int.castRingHom ℂ)
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  have ht : Bᵀ * A'ᵀ = 1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using (congrArg Matrix.transpose hB)
  have hinj : Function.Injective A'ᵀ.mulVec := by
    intro u v he
    have hh := congrArg (fun f => Bᵀ.mulVec f) he
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,ht,Matrix.one_mulVec,Matrix.one_mulVec] at hh
    exact hh
  have hi : LinearIndependent ℂ A'.row := Matrix.mulVec_injective_iff.mp hinj
  refine ⟨hi,(Submodule.eq_of_le_of_finrank_le ?_ ?_).symm⟩
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    have hz : F' * A'ᵀ = 0 := by
      calc
        _ = (F * Aᵀ).map (Int.castRingHom ℂ) := by rw [Matrix.map_mul]; rfl
        _ = 0 := by
          rw [hFA]
          ext i j
          exact map_zero (Int.castRingHom ℂ)
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 6) ℂ => M.mulVec (Pi.single i 1)) hz
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_single_one,Matrix.zero_mulVec] at hh
    exact hh
  · rw [finrank_span_eq_card hi,Fintype.card_fin]
    have hd := F'.mulVecLin.finrank_range_add_finrank_ker
    have ht' : LinearMap.range F'.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr (show Function.Surjective F'.mulVecLin from hF)
    rw [ht',finrank_top] at hd
    rw [show finrank ℂ (Fin 3 → ℂ) = 3 by simp, show finrank ℂ (Fin 9 → ℂ) = 9 by simp] at hd
    change finrank ℂ (LinearMap.ker F'.mulVecLin) ≤ 6
    omega

theorem actualCrossSourceChart150 :
    LinearIndependent ℂ (sourceRadials150.map (Int.castRingHom ℂ)).row ∧
    LinearMap.ker (sourceQuotient150.map (Int.castRingHom ℂ)).mulVecLin =
       span ℂ (Set.range (sourceRadials150.map (Int.castRingHom ℂ)).row) := exact_core_chart150 _ _ source_radials_surj150
  source_quotient_surj150 source_quotient_kills150

theorem actualCrossTargetChart150 :
    LinearIndependent ℂ (targetRadials150.map (Int.castRingHom ℂ)).row ∧
    LinearMap.ker (targetQuotient150.map (Int.castRingHom ℂ)).mulVecLin =
       span ℂ (Set.range (targetRadials150.map (Int.castRingHom ℂ)).row) := exact_core_chart150 _ _ target_radials_surj150
  target_quotient_surj150 target_quotient_kills150

#print axioms actualCrossSourceChart150
#print axioms actualCrossTargetChart150
end
end RectangularH3.FortyEight.SmallWide
