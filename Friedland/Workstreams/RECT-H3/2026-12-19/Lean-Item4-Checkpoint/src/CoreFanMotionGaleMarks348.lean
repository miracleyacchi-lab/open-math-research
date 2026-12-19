import CoreFanMotionSeedOpen342

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

/-- Every full-row-rank Gale matrix on the fixed labels is realized by actual
third coordinates of the required size, keeping both other factors fixed.
Its relation space is exactly the kernel of the physical third-mark matrix. -/
theorem full_gale_lifts_actual_marks348 {a b c r : ℕ} {H : Type*}
    [Fintype H] [DecidableEq H]
    (s : H ⊕ Fin c ≃ Fin r) (m : Mark293 a b c r)
    (Γ : Matrix H (H ⊕ Fin c) ℂ) (hΓ : Γ.rank=Fintype.card H) :
    ∃ m' : Mark293 a b c r, m'.x=m.x ∧ m'.y=m.y ∧
      (literalThird343 s m').rank=c ∧
      LinearMap.ker (literalThird343 s m').mulVecLin=galeRelation Γ := by
  let Q := galeThird Γ
  have hQ : finrank ℂ Q = c := by
    have h := gale_mark_dimension Γ
    rw [hΓ,Fintype.card_sum,Fintype.card_fin] at h
    change finrank ℂ Q + Fintype.card H = Fintype.card H + c at h
    omega
  let E : Q ≃ₗ[ℂ] (Fin c → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (hQ.trans (Module.finrank_fin_fun ℂ).symm)
  let m' : Mark293 a b c r := ⟨m.x,m.y,fun t j => E (galeMark Γ (s.symm t)) j⟩
  let Z := literalThird343 s m'
  have hz : Z.mulVecLin=E.toLinearMap.comp (galeRelation Γ).mkQ := by
    apply (Pi.basisFun ℂ (H ⊕ Fin c)).ext
    intro i
    rw [Pi.basisFun_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one,LinearMap.comp_apply]
    funext j
    change E (galeMark Γ (s.symm (s i))) j = E (galeMark Γ i) j
    rw [s.symm_apply_apply]
  refine ⟨m',rfl,rfl,?_,?_⟩
  · change finrank ℂ (LinearMap.range Z.mulVecLin) = c
    have hSurj : Function.Surjective (E.toLinearMap.comp (galeRelation Γ).mkQ) := by
      change Function.Surjective ((E : Q → Fin c → ℂ) ∘ (galeRelation Γ).mkQ)
      exact E.surjective.comp (galeRelation Γ).mkQ_surjective
    rw [hz,LinearMap.range_eq_top.mpr hSurj,finrank_top,Module.finrank_pi,Fintype.card_fin]
  · ext u
    rw [LinearMap.mem_ker,hz,LinearMap.comp_apply]
    change E ((galeRelation Γ).mkQ u)=0 ↔ _
    rw [← E.map_zero,E.injective.eq_iff,← LinearMap.mem_ker,Submodule.ker_mkQ]

#print axioms full_gale_lifts_actual_marks348
end
end RectangularH3.FortyEight.SmallWide
