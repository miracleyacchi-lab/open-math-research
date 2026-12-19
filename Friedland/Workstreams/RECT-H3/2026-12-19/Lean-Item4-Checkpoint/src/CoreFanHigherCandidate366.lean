import CoreFanHigherGraphTransport364
import CoreFanHigherQuotient218

/-! Normalize a direct-sum candidate *in the same physical quotient*.
The hypotheses concern the original marked planes: the donor stack is
injective, each of the two extra planes completes it, and deleting any
donor block makes the h-th plane transverse to the remaining donor stack. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

theorem higherCandidate_normalize366 {m d D : ℕ} {Q : Type} [Fintype Q]
    (A : (Fin m → HigherV216 ℂ d) →ₗ[ℂ] (Q→ℂ))
    (B C₀ : HigherV216 ℂ d →ₗ[ℂ] (Q→ℂ))
    (hDim : Fintype.card Q=m*(d+1)+D)
    (ha : Function.Injective A)
    (hb : Function.Surjective (fun z : (Fin m → HigherV216 ℂ d) × HigherV216 ℂ d =>
      A z.1+B z.2))
    (hc : Function.Surjective (fun z : (Fin m → HigherV216 ℂ d) × HigherV216 ℂ d =>
      A z.1+C₀ z.2))
    (ht : ∀ (i : Fin m) (x : Fin m → HigherV216 ℂ d) (v : HigherV216 ℂ d),
      x i=0 → A x+B v=0 → v=0) :
    ∃ (iso : (HigherGraphOut364 m d D → ℂ) ≃ₗ[ℂ] (Q→ℂ))
      (F Z : HigherV216 ℂ d →ₗ[ℂ] ((Fin m → HigherV216 ℂ d) × (Fin D→ℂ))),
      (∀ x, higherPhysicalQuotient364 iso (x,0)=A x) ∧
      (higherPhysicalQuotient364 iso).toLinearMap.comp F = B ∧
      (higherPhysicalQuotient364 iso).toLinearMap.comp Z = C₀ ∧
      Function.Surjective (higherProjection211 F) ∧
      Function.Surjective (higherProjection211 Z) ∧
      ∀ i, Function.Injective ((higherBlock211 F i).comp (higherProjection211 F).ker.subtype) := by
  let X := (Fin m → HigherV216 ℂ d)
  obtain ⟨D₀,L,hL⟩ := higherQuotientCoordinates218 A ha
  have hd := higherQuotientDimension218 D₀ L
  have hx : finrank ℂ X = m*(d+1) := by simp [X,Module.finrank_pi_fintype]
  rw [show finrank ℂ (Fin m → HigherV216 ℂ d) = _ from hx,
    Module.finrank_fintype_fun_eq_card,hDim] at hd
  let J : D₀ ≃ₗ[ℂ] (Fin D→ℂ) := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; omega)
  let K : (Q→ℂ) ≃ₗ[ℂ] (X × (Fin D→ℂ)) :=
    L.trans (LinearEquiv.prodCongr (LinearEquiv.refl ℂ X) J)
  let iso : (HigherGraphOut364 m d D → ℂ) ≃ₗ[ℂ] (Q→ℂ) :=
    higherOutRead353.symm.trans K.symm
  let F := K.toLinearMap.comp B
  let Z := K.toLinearMap.comp C₀
  have ho : higherPhysicalQuotient364 iso = K.symm := by
    ext x i
    change K.symm (higherOutRead353.symm (higherOutRead353 x)) i = K.symm x i
    rw [LinearEquiv.symm_apply_apply]
  have hKA (x : X) : K (A x) = (x,0) := by
    change LinearEquiv.prodCongr (LinearEquiv.refl ℂ X) J (L (A x)) = _
    rw [hL]
    exact Prod.ext rfl (map_zero J)
  have hA (x : X) : K.symm (x,0)=A x := by
    rw [←hKA,LinearEquiv.symm_apply_apply]
  refine ⟨iso,F,Z,?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [ho,hA]
  · rw [ho]
    apply LinearMap.ext
    intro v
    exact K.symm_apply_apply (B v)
  · rw [ho]
    apply LinearMap.ext
    intro v
    exact K.symm_apply_apply (C₀ v)
  · intro y
    obtain ⟨⟨x,v⟩,hv⟩ := hb (K.symm (0,y))
    have hh := congrArg Prod.snd (congrArg K hv)
    refine ⟨v,?_⟩
    change (K (B v)).2 = y
    simpa only [map_add,hKA,LinearEquiv.apply_symm_apply,Prod.snd_add,zero_add] using hh
  · intro y
    obtain ⟨⟨x,v⟩,hv⟩ := hc (K.symm (0,y))
    have hh := congrArg Prod.snd (congrArg K hv)
    refine ⟨v,?_⟩
    change (K (C₀ v)).2 = y
    simpa only [map_add,hKA,LinearEquiv.apply_symm_apply,Prod.snd_add,zero_add] using hh
  · intro i
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hy : (K (B v.val)).1 i = 0 := hv
    have hz : (K (B v.val)).2 = 0 := LinearMap.mem_ker.mp v.property
    let x : X := -(K (B v.val)).1
    have hx : x i=0 := by
      change -((K (B v.val)).1 i)=0
      rw [hy,neg_zero]
    have hzero : A x+B v.val=0 := by
      apply K.injective
      rw [map_add,hKA,map_zero]
      apply Prod.ext
      · exact neg_add_cancel _
      · simp [hz]
    exact Subtype.ext (ht i x v.val hx hzero)

#print axioms higherCandidate_normalize366
end
end RectangularH3.FortyEight.SmallWide
