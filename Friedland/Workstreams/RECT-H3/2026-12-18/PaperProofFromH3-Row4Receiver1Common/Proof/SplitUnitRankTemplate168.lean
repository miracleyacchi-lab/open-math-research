import SplitUnitSeat162
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split168
open Matrix MvPolynomial Submodule
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split162 RectangularH3.FirstAxes.SixOne
noncomputable section

variable {I : Type*} {r b s : ℕ}

/-- A unit-only block is specified by genuine labels outside the fixed
receiver head. No property of a numeric matrix is part of the input. -/
structure UnitBlock (own : Fin s ↪ Fin r) where
  labels : I → Fin (b-s) ↪ Fin r
  apart : ∀ v i j, own i ≠ labels v j

variable {own : Fin s ↪ Fin r} (U : UnitBlock (I:=I) (b:=b) own)

def unitPoly (E : Fin s ⊕ Fin (b-s) ≃ Fin b) (i : I) :
    Matrix (Fin (b-s)) (Fin (b-s)) (MvPolynomial (RawVar r b) ℂ) :=
  (markRows (b:=b) (U.labels i) * polyHead (b:=b) E (markRows own))ᵀ

theorem unitPoly_col (E : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (i : I) (p : RawVar r b → ℂ) (j : Fin (b-s)) :
    ((unitPoly U E i).map (eval p)).col j =
      vecMul (fun k => p (U.labels i j,k)) ((polyHead (b:=b) E (markRows own)).map (eval p)) := by
  funext k
  change eval p ((markRows (b:=b) (U.labels i) * polyHead (b:=b) E (markRows own)) j k) = _
  rw [Matrix.mul_apply,Matrix.vecMul,dotProduct,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul]
  simp only [markRows,rawPoly,eval_X,Matrix.map_apply]

theorem unitPoly_local (E : Fin s ⊕ Fin (b-s) ≃ Fin b) (i : I) :
    ∃ p : RawVar r b → ℂ, Function.Surjective (((unitPoly U E i).map (eval p)).mulVec) := by
  obtain ⟨p,h⟩ := unit_seat_local E own (U.labels i) (U.apart i)
  refine ⟨p,?_⟩
  change Function.Surjective ⇑(((unitPoly U E i).map (eval p)).mulVecLin)
  apply LinearMap.range_eq_top.mp
  rw [Matrix.range_mulVecLin,show ((unitPoly U E i).map (eval p)).col = _ from funext (unitPoly_col U E i p)]
  exact h

/-- One generic proof handles every all-unit seat of any receiver, and
can be combined with additional polynomial guards at no new rank test. -/
theorem unitPoly_common [Fintype I] (E : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (den : MvPolynomial (RawVar r b) ℂ) (hd : den≠0) :
    ∃ p : RawVar r b → ℂ, eval p den≠0 ∧
      ∀ i, Function.Surjective (((unitPoly U E i).map (eval p)).mulVec) :=
  normalized_common_receiver_open (unitPoly U E) (unitPoly_local U E) hd

#print axioms unitPoly_common
end
end RectangularH3.SmallWide.Split168
