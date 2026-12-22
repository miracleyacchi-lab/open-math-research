import HigherActualT0ObstructionHitRelink1300

namespace RectangularH3.LowDeficit
open MvPolynomial

/-- Full marked record obstruction after fixing the same actual private
core readback and varying the shared scalar cells. The specialization
does not forget the private cells; it plugs in their actual coefficients. -/
theorem higher_t0_whole_record_specialize
    {Core Scalar : Type*} (Fc : Core → ℂ) (S : Scalar → ℂ)
    (P : MvPolynomial (Core ⊕ Scalar) ℂ) :
    eval S (bind₁ (Sum.elim (fun q => C (Fc q)) X) P) = eval (Sum.elim Fc S) P := by
  change eval₂Hom (RingHom.id ℂ) S (bind₁ _ P) = _
  rw [eval₂Hom_bind₁]
  change eval (fun q => eval S (Sum.elim (fun q => C (Fc q)) X q)) P = _
  have he : (fun q => eval S (Sum.elim (fun q => C (Fc q)) X q)) = Sum.elim Fc S := by
    funext q
    cases q <;> simp
  rw [he]

#print axioms higher_t0_whole_record_specialize
end RectangularH3.LowDeficit
