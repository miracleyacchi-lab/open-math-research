import CoreFanSharedSectionQuotientJet616
import CoreFanSameGramSharedSections613

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Polynomial MvPolynomial RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 550000 in
/-- Read any prescribed whole/owned section of the shared fixed-pair
Gram curve in the constant physical quotient. The same section provides
both genuine owner annihilation and the original canonical border residual. -/
theorem shared_vertical_physical628 {a b c r : ℕ} {σ Y : Type*}
    [AddCommGroup Y] [Module ℂ Y]
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : ℂ → σ → ℂ) (m : Mark293 a b c r)
    (F : Matrix (Fin r × Row302 a b c) (Frame302 a b c r) (Polynomial ℂ))
    (X : Matrix (Fin a × Fin b) (Frame302 a b c r) ℂ)
    (e : Polynomial ℂ)
    (hSection : SharedFrozenSections613 inc word (x 0) x e m)
    (hContact : ∀ t, e.eval t≠0 →
      (ker (atParam F t).mulVecLin).map X.mulVecLin=extendedContact308 inc word (x t))
    (hF : ∀ t, e.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (M : (Fin a × Fin b → ℂ) →ₗ[ℂ] Y) (hM : Function.Surjective M)
    (hRad : ∀ t, e.eval t≠0 → ker M≤(ker (atParam F t).mulVecLin).map X.mulVecLin)
    (s : ℂ) (dF : Matrix (Fin r × Row302 a b c) (Frame302 a b c r) ℂ)
    (hF1 : pCoeff 1 F=s • atParam F 0+dF)
    (l : Module.Dual ℂ Y) (q : Module.Dual ℂ (Fin r × Row302 a b c → ℂ))
    (hq : ∀ v, q (atParam F 0 *ᵥ v)=l (M (X *ᵥ v)))
    (hl : M.dualMap l∈(extendedContact308 inc word (x 0)).dualAnnihilator)
    (i : Option (Fin r))
    (hi : ∀ j, i=some j → fixedPairMatrix364 m j *ᵥ
      ((dotProductEquiv ℂ (Fin a × Fin b)).symm (M.dualMap l))=0) :
    ∃ (g : Polynomial ℂ) (L : ℂ → Module.Dual ℂ Y) (dL : Module.Dual ℂ Y),
      g.eval 0≠0 ∧ (∀ t, g.eval t≠0 → e.eval t≠0) ∧ L 0=l ∧
      (∀ y, HasDerivAt (fun t => L t y) (dL y) 0) ∧
      (∀ t, g.eval t≠0 →
        M.dualMap (L t)∈(extendedContact308 inc word (x t)).dualAnnihilator ∧
        ∀ j, i=some j → fixedPairMatrix364 m j *ᵥ
          ((dotProductEquiv ℂ (Fin a × Fin b)).symm (M.dualMap (L t)))=0) ∧
      ∀ v ∈ ker (atParam F 0).mulVecLin, dL (M (X *ᵥ v))=q (dF *ᵥ v) := by
  classical
  let D := dotProductEquiv ℂ (Fin a × Fin b)
  let z := D.symm (M.dualMap l)
  have hz : D z=M.dualMap l := D.apply_symm_apply _
  obtain ⟨g,hg,hge,hParts⟩ := hSection
  obtain ⟨hOuter,hOwner⟩ := hParts z (by rwa [hz])
  have hChoice : ∃ N : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
      (atParam N 0).col ()=z ∧
      ∀ t, g.eval t≠0 → D ((atParam N t).col ())∈(extendedContact308 inc word (x t)).dualAnnihilator ∧
        ∀ j, i=some j → fixedPairMatrix364 m j *ᵥ ((atParam N t).col ())=0 := by
    cases i with
    | none =>
      obtain ⟨N,hN,hNo⟩ := hOuter
      exact ⟨N,hN,fun t ht => ⟨hNo t ht,by simp⟩⟩
    | some j =>
      obtain ⟨N,hN,hNi⟩ := hOwner j (hi j rfl)
      refine ⟨N,hN,fun t ht => ⟨(hNi t ht).1,fun l hl => ?_⟩⟩
      have hh := Option.some.inj hl
      subst l
      exact (hNi t ht).2
  obtain ⟨N,hN,hGood⟩ := hChoice
  obtain ⟨L,dL,hD,hInit,hMove,hJet⟩ := shared_section_quotient_jet616 F X N g hg
    (fun t ht => hF t (hge t ht))
    (fun t ht => by rw [hContact t (hge t ht)]; exact (hGood t ht).1)
    M hM (fun t ht => hRad t (hge t ht)) s dF hF1 q (fun v => by
      rw [hN,hz]
      exact hq v)
  refine ⟨g,L,dL,hg,hge,?_,hD,fun t ht => ?_,hJet⟩
  · apply (LinearMap.dualMap_injective_of_surjective hM)
    apply LinearMap.ext
    intro v
    have h := hInit v
    rw [hN,hz] at h
    exact h
  · obtain ⟨hMoved,hTests⟩ := hMove t ht
    rw [hContact t (hge t ht)] at hMoved
    exact ⟨hMoved,fun j hj => hTests _ ((hGood t ht).2 j hj)⟩

#print axioms shared_vertical_physical628
end
end RectangularH3.FortyEight.SmallWide
