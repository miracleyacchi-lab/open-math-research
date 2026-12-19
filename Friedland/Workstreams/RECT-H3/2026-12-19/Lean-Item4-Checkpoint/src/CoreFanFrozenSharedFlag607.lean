import CoreFanRationalSharedFlag606
import CoreFanSameGramRationalWordArc605

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact
open RectangularH3.Projective.MotionLift
noncomputable section

theorem frozen_owner_pair_test607 {a b c r : ℕ}
    (m : Mark293 a b c r) (u : Arm293 a b c r → ℂ)
    (hx : ∀ i j, literalMarkPack294 m (i,.inl j)=u (i,.inl j))
    (hy : ∀ i j, literalMarkPack294 m (i,.inr (.inl j))=u (i,.inr (.inl j)))
    (i : Fin r) :
    ((extendedPair308 (Function.Embedding.refl (Arm293 a b c r)) i).transpose).map (eval u)=
      fixedPairMatrix364 m i := by
  rw [Matrix.transpose_map,extendedPair_eval308,fixedPairMatrix364]
  rw [show u ∘ Function.Embedding.refl (Arm293 a b c r)=u from rfl]
  congr 1
  apply Matrix.ext
  rintro ⟨j,k⟩ (l|l)
  · by_cases h : j=l <;> simp [pairPoly300,Matrix.map_apply,hy,h]
  · by_cases h : k=l <;> simp [pairPoly300,Matrix.map_apply,hx,h]

set_option maxHeartbeats 450000 in
/-- One rational original configuration carries the entire outer plane and
every labelled inner kernel. Only the pair-test readout must be polynomial
on this arc (it is constant on the fixed-pair vertical word). -/
theorem actual_frozen_shared_flag607 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ) :
    Generic (fun x₀ : σ → ℂ =>
      ∀ (x : ℂ → σ → ℂ) (p q : σ → Polynomial ℂ) (e : Polynomial ℂ)
        (m : Mark293 a b c r),
        x 0=x₀ → e.eval 0≠0 → (∀ j, (q j).eval 0≠0) →
        (∀ t, e.eval t≠0 → ∀ j, (q j).eval t*x t j=(p j).eval t) →
        (∀ t, e.eval t≠0 →
          (∀ i j, literalMarkPack294 m (i,.inl j)=(x t ∘ inc) (i,.inl j)) ∧
          (∀ i j, literalMarkPack294 m (i,.inr (.inl j))=(x t ∘ inc) (i,.inr (.inl j)))) →
        ∃ g : Polynomial ℂ, g.eval 0≠0 ∧ (∀ t, g.eval t≠0 → e.eval t≠0) ∧
        ∀ z : Fin a × Fin b → ℂ,
          dotProductEquiv ℂ (Fin a × Fin b) z∈(extendedContact308 inc word x₀).dualAnnihilator →
          (∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ), (atParam V 0).col ()=z ∧
            ∀ t, g.eval t≠0 →
              dotProductEquiv ℂ (Fin a × Fin b) ((atParam V t).col ())∈
                (extendedContact308 inc word (x t)).dualAnnihilator) ∧
          ∀ i, fixedPairMatrix364 m i *ᵥ z=0 →
            ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ), (atParam V 0).col ()=z ∧
              ∀ t, g.eval t≠0 →
                dotProductEquiv ℂ (Fin a × Fin b) ((atParam V t).col ())∈
                  (extendedContact308 inc word (x t)).dualAnnihilator ∧
                fixedPairMatrix364 m i *ᵥ ((atParam V t).col ())=0) := by
  apply (actual_rational_shared_flag606 inc word).mono
  intro x₀ hx x p q e m h₀ he hq hCoord hPair
  let Q := fun i => (fixedPairMatrix364 m i).map Polynomial.C
  have hTest (t : ℂ) (ht : e.eval t≠0) (i : Fin r) :
      atParam (Q i) t=((extendedPair308 inc i).transpose).map (eval (x t)) := by
    rw [show atParam (Q i) t=fixedPairMatrix364 m i by simp [Q,atParam_const],
      Matrix.transpose_map,extendedPair_eval308,fixedPairMatrix364]
    congr 1
    have h := frozen_owner_pair_test607 m (x t ∘ inc) (hPair t ht).1 (hPair t ht).2 i
    rw [Matrix.transpose_map,extendedPair_eval308,fixedPairMatrix364] at h
    exact Matrix.transpose_injective h.symm
  obtain ⟨g,hg,hGood,hV⟩ := hx x p q e Q h₀ he hq hCoord hTest
  have hEval (i : Fin r) (t : ℂ) : atParam (Q i) t=fixedPairMatrix364 m i := by simp [Q,atParam_const]
  refine ⟨g,hg,hGood,?_⟩
  simpa only [hEval] using hV

#print axioms actual_frozen_shared_flag607
end
end RectangularH3.FortyEight.SmallWide
