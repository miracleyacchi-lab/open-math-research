import CoreFanScalarCoordinates199

/-! Carry the existing scalar unshear into the joint guard, fixing every
intrinsic graph coordinate. This protects arbitrary coupled guards, not
just products of separate scalar and graph guards. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial
noncomputable section
variable {p s k T : ℕ} {Q κ : Type*} {mark : Fin k ↪ Fin p}
  (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))

def fanJointScalarSubst330 (sgn : ℂ) :
    (κ ⊕ ScalarGuardIndex199 mark s Q) → MvPolynomial (κ ⊕ ScalarGuardIndex199 mark s Q) ℂ
  | .inl g => X (.inl g)
  | .inr (.inl j,u) => X (.inr (.inl j,u))
  | .inr (.inr x,u) =>
    X (.inr (.inr x,u)) + C sgn * X (.inr (.inl ((extra x).1,x.val.2),u))

theorem fan_joint_unshear_nonzero330
    (P : MvPolynomial (κ ⊕ ScalarGuardIndex199 mark s Q) ℂ) (hP : P ≠ 0) :
    bind₁ (fanJointScalarSubst330 extra (-1)) P ≠ 0 := by
  intro h
  apply hP
  have hr : bind₁ (fanJointScalarSubst330 extra 1)
      (bind₁ (fanJointScalarSubst330 extra (-1)) P) = P := by
    rw [bind₁_bind₁]
    have he : (fun i : κ ⊕ ScalarGuardIndex199 mark s Q => bind₁ (fanJointScalarSubst330 extra 1)
        (fanJointScalarSubst330 extra (-1) i)) = X := by
      funext i
      rcases i with j | ⟨j | x,u⟩ <;> simp [fanJointScalarSubst330]
    rw [he,bind₁_X_left]
    rfl
  simpa only [h,map_zero] using hr.symm

theorem fan_joint_unshear_eval330 (g : κ → ℂ)
    (f : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ))
    (P : MvPolynomial (κ ⊕ ScalarGuardIndex199 mark s Q) ℂ) :
    eval (Sum.elim g (fun i => f (scalarGuardCell198 mark extra i.1) i.2))
      (bind₁ (fanJointScalarSubst330 extra (-1)) P) =
      eval (Sum.elim g (literalScalarValue199 (mark:=mark) f)) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P R hp hr => simp only [map_add,hp,hr]
  | mul_X P i hp =>
    simp only [map_mul,hp,bind₁_X_right,eval_X]
    congr 1
    rcases i with g | ⟨⟨j,l⟩ | x,u⟩
    · simp [fanJointScalarSubst330]
    · simp [fanJointScalarSubst330,scalarGuardCell198,literalScalarValue199]
    · simp [fanJointScalarSubst330,scalarGuardCell198,literalScalarValue199,
        Pi.add_apply,addedCell192]

#print axioms fan_joint_unshear_nonzero330
#print axioms fan_joint_unshear_eval330
end
end RectangularH3.FortyEight.SmallWide
