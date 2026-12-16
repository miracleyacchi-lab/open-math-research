import SplitOneWaste
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.Contact
open Module
open scoped Matrix
variable {K : Type*} [Field K]

def squareDiagnostic (n : ℕ) : SquareRows n := .inr (.inr (.inr ()))

def squarePrivateProjection (n : ℕ) :
    (SquareAxis n × Bool → K) →ₗ[K] (SquareAxis n → K) where
  toFun w a := w (a,false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem squareActual_injective (n : ℕ) :
    Function.Injective (squareActualMatrix (K := K) n).mulVec := by
  have hd : finrank K (SquareRows n → K) = finrank K (SquareAxis n × Bool → K) := by
    simp [SquareRows,SquareAxis,Fintype.card_sum,Fintype.card_prod]
    omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (squareActualMatrix (K := K) n).mulVecLin) hd).mpr
    (squareActualMatrix_surjective n)

theorem squareDiagnostic_entry (n : ℕ) :
    (squareActualMatrix (K := K) n).mulVec (Pi.single (squareDiagnostic n) 1) =
      fun a => if a = (.inl 0,true) then 1 else 0 := by
  funext a
  by_cases h : a = (.inl 0,true) <;>
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,squareDiagnostic,squareActualMatrix,
      squareLimitMatrix,squarePlacement,wasteIndex,h]

/-- The augmented diagnostic is excluded from the genuine rows, yet
the genuine rows cover the whole private slot because this diagnostic
has zero private projection. -/
theorem square_true_private_and_diagnostic_excluded (n : ℕ) :
    (∀ v : SquareAxis n → K, ∃ u : SquareRows n → K, u (squareDiagnostic n) = 0 ∧
      squarePrivateProjection n ((squareActualMatrix n).mulVec u) = v) ∧
    (∀ u : SquareRows n → K, u (squareDiagnostic n) = 0 →
      (squareActualMatrix n).mulVec u ≠ (squareActualMatrix n).mulVec
        (Pi.single (squareDiagnostic n) (1 : K))) := by
  constructor
  · intro v
    let z : SquareAxis n × Bool → K := fun (a,b) => if b then 0 else v a
    obtain ⟨u,hu⟩ := squareActualMatrix_surjective (K := K) n z
    let w : SquareRows n → K := Pi.single (squareDiagnostic n) (1 : K)
    refine ⟨u - u (squareDiagnostic n) • w,by simp [w],?_⟩
    change squarePrivateProjection n ((squareActualMatrix n).mulVecLin
      (u - u (squareDiagnostic n) • w)) = v
    rw [map_sub,map_smul,map_sub,map_smul]
    change squarePrivateProjection n ((squareActualMatrix n).mulVec u) -
      u (squareDiagnostic n) • squarePrivateProjection n ((squareActualMatrix n).mulVec w) = v
    rw [hu]
    have hw : squarePrivateProjection n ((squareActualMatrix n).mulVec w) = 0 := by
      unfold w
      rw [squareDiagnostic_entry]
      funext a
      change (if (a,false) = (.inl 0,true) then 1 else 0) = 0
      simp
    rw [hw,smul_zero,sub_zero]
    rfl
  · intro u hu he
    have h := congrFun (squareActual_injective (K := K) n he) (squareDiagnostic n)
    simp [hu] at h

#print axioms square_true_private_and_diagnostic_excluded
end RectangularH3.Contact
