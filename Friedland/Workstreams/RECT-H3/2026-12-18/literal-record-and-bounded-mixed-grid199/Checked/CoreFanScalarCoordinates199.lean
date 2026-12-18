import CoreFanActualScalarComplete198
import Mathlib.Algebra.MvPolynomial.Monad

/-! The non-mark prescriptions are given on the sheared basis. These
polynomial automorphisms make them actual unmarked coordinate values
without changing nonvanishing of a guard. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial
variable {p s k T : ℕ} {Q : Type*} {mark : Fin k ↪ Fin p}
  (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))

abbrev ScalarGuardIndex199 (mark : Fin k ↪ Fin p) (s : ℕ) (Q : Type*) :=
  ReserveNonmark192 mark s × Q

noncomputable def scalarCoordinateSubst199 (sgn : ℂ) :
    ScalarGuardIndex199 mark s Q → MvPolynomial (ScalarGuardIndex199 mark s Q) ℂ
  | (.inl j, u) => X (.inl j,u)
  | (.inr x, u) => X (.inr x,u) + C sgn * X (.inl ((extra x).1,x.val.2),u)

theorem scalar_unShear_guard_nonzero199
    (P : MvPolynomial (ScalarGuardIndex199 mark s Q) ℂ) (hP : P ≠ 0) :
    bind₁ (scalarCoordinateSubst199 extra (-1)) P ≠ 0 := by
  intro h
  apply hP
  have hr : bind₁ (scalarCoordinateSubst199 (Q:=Q) extra 1)
        (bind₁ (scalarCoordinateSubst199 extra (-1)) P) = P := by
    rw [bind₁_bind₁]
    have he : (fun i => bind₁ (scalarCoordinateSubst199 (Q:=Q) extra 1)
        (scalarCoordinateSubst199 extra (-1) i)) = X := by
      funext i
      rcases i with ⟨j | x,u⟩
      · simp [scalarCoordinateSubst199]
      · simp [scalarCoordinateSubst199]
    rw [he,bind₁_X_left]
    rfl
  simpa only [h,map_zero] using hr.symm

def literalScalarValue199
    (L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ)) :
    ScalarGuardIndex199 mark s Q → ℂ :=
  fun
    | (.inl (j,l),u) => L (Pi.single (.inr j,l) 1) u
    | (.inr x,u) => L (Pi.single (baseCell192 mark x) 1) u

theorem scalar_unShear_guard_eval199
    (L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ))
    (P : MvPolynomial (ScalarGuardIndex199 mark s Q) ℂ) :
    eval (fun i => L (scalarGuardCell198 mark extra i.1) i.2)
      (bind₁ (scalarCoordinateSubst199 extra (-1)) P) =
      eval (literalScalarValue199 (mark:=mark) L) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P R hp hr => simp only [map_add,hp,hr]
  | mul_X P i hp =>
    simp only [map_mul,hp,bind₁_X_right,eval_X]
    congr 1
    rcases i with ⟨⟨j,l⟩ | x,u⟩
    · simp [scalarCoordinateSubst199,scalarGuardCell198,literalScalarValue199]
    · simp [scalarCoordinateSubst199,scalarGuardCell198,literalScalarValue199,
        Pi.add_apply,addedCell192]

#print axioms scalar_unShear_guard_nonzero199
#print axioms scalar_unShear_guard_eval199
end RectangularH3.FortyEight.SmallWide
