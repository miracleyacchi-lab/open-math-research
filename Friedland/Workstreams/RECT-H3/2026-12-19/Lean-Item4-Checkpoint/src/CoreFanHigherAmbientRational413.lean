import CoreFanHigherAmbientAdapter412

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {σ J Q : Type} [Fintype J] [Fintype Q] [DecidableEq J] [DecidableEq Q]

def higherAmbientDen413 (B : Matrix (J ⊕ Q) J (MvPolynomial σ ℂ)) :=
  (higherAmbientPoly412 B).det

def higherAmbientNum413 (B : Matrix (J ⊕ Q) J (MvPolynomial σ ℂ)) :
    σ ⊕ (Q × (J ⊕ Q)) → MvPolynomial (HigherAmbientVar412 σ J Q) ℂ :=
  Sum.elim (fun i => X (.inl i) * higherAmbientDen413 B)
    (fun i => fanQuotientTail348 (higherAmbientPoly412 B).adjugate i.1 i.2)

set_option maxHeartbeats 1400000 in
theorem higherAmbient_rational413 (B : Matrix (J ⊕ Q) J (MvPolynomial σ ℂ))
    (u : HigherAmbientVar412 σ J Q → ℂ)
    (hu : eval u (higherAmbientDen413 B) ≠ 0) :
    (fun i => eval u (higherAmbientNum413 B i) / eval u (higherAmbientDen413 B)) =
      Sum.elim (u ∘ Sum.inl)
        (fun i => fanQuotientTail348 ((higherAmbientPoly412 B).map (eval u))⁻¹ i.1 i.2) := by
  funext i
  rcases i with i | ⟨q,j⟩
  · simp only [higherAmbientNum413,Sum.elim_inl,Function.comp_apply,map_mul,eval_X]
    exact mul_div_cancel_right₀ _ hu
  · simp only [higherAmbientNum413,Sum.elim_inr,higherAmbientDen413]
    let A := higherAmbientPoly412 B
    change eval u (fanQuotientTail348 A.adjugate q j) / eval u A.det =
      fanQuotientTail348 (A.map (eval u))⁻¹ q j
    rw [(eval u).map_det,RingHom.mapMatrix_apply]
    have hAdj : eval u (fanQuotientTail348 A.adjugate q j) =
        (A.map (eval u)).adjugate (.inr q) j := by
      change (A.adjugate.map (eval u)) (.inr q) j = _
      exact congrFun (congrFun ((eval u).map_adjugate A) (.inr q)) j
    rw [hAdj]
    simp [fanQuotientTail348,Matrix.inv_def,Ring.inverse_eq_inv,div_eq_mul_inv,mul_comm]

#print axioms higherAmbient_rational413
end
end RectangularH3.FortyEight.SmallWide
