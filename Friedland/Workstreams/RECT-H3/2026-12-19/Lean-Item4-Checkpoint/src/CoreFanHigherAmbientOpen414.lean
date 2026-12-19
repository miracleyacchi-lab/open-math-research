import CoreFanHigherAmbientRational413

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section
variable {σ J Q : Type} [Fintype J] [Fintype Q] [DecidableEq J] [DecidableEq Q]

theorem higherAmbient_guard414
    (B : Matrix (J ⊕ Q) J (MvPolynomial σ ℂ))
    (x : σ → ℂ) (M : Matrix Q (J ⊕ Q) ℂ)
    (hBi : Function.Injective (B.map (eval x)).mulVec)
    (hB : M * B.map (eval x)=0) (hM : Function.Surjective M.mulVec)
    (P : MvPolynomial (σ ⊕ (Q × (J ⊕ Q))) ℂ)
    (hP : eval (Sum.elim x (fun i => M i.1 i.2)) P ≠ 0) :
    Generic (fun u : HigherAmbientVar412 σ J Q → ℂ =>
      let A := (higherAmbientPoly412 B).map (eval u)
      A.det ≠ 0 ∧
      eval (Sum.elim (u ∘ Sum.inl) (fun i => fanQuotientTail348 A⁻¹ i.1 i.2)) P ≠ 0) := by
  obtain ⟨u,hux,hdet,hread⟩ := higherAmbient_readback412 B x M hBi hB hM
  let D := higherAmbientDen413 B
  let N := higherAmbientNum413 B
  let H := fanRecordGuardNum286 D N P
  have hD (v : HigherAmbientVar412 σ J Q → ℂ) : eval v D = ((higherAmbientPoly412 B).map (eval v)).det := by
    dsimp only [D,higherAmbientDen413]
    exact (eval v).map_det _
  have huD : eval u D ≠ 0 := by rw [hD]; exact hdet
  have hH : eval u H ≠ 0 := by
    rw [show H = _ from rfl,fan_record_guard_clear286 D N P u huD,
      higherAmbient_rational413 B u huD,hux,hread]
    exact mul_ne_zero (pow_ne_zero _ huD) hP
  refine ⟨D*H,mul_ne_zero (fun hz => huD (by rw [hz,map_zero]))
    (fun hz => hH (by rw [hz,map_zero])),?_⟩
  intro v hv
  rw [map_mul] at hv
  have hvD := left_ne_zero_of_mul hv
  refine ⟨(hD v) ▸ hvD,?_⟩
  have hn := right_ne_zero_of_mul hv
  rw [show H = _ from rfl,fan_record_guard_clear286 D N P v hvD,higherAmbient_rational413 B v hvD] at hn
  exact right_ne_zero_of_mul hn

#print axioms higherAmbient_guard414
end
end RectangularH3.FortyEight.SmallWide
