import HigherActualJoinedTensor1552Relink1328
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace RectangularH3.LowDeficit
open TensorProduct Module RectangularH3.FiveCorePoles.Cotangent
open scoped TensorProduct

/-- Transport the actual joined kernel to a roster of r genuine tensors.
In the chosen literal marks, the original factors are retained (not
merely their product or span), for subsequent raw normalization. -/
theorem higher_actual_marked_tensor_roster1600
    {I U Y W K M : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (G : I → U →ₗ[ℂ] W) (C : I → Y →ₗ[ℂ] W)
    (B : Basis K ℂ (LinearMap.ker (higher_t0_quotient G C)))
    (emb : M ↪ K) (mark : M → I) (my : M → Y)
    (hMark : ∀ m, (B (emb m)).val =
      (0,thirdPureRow (Pi.single (mark m) 1) (my m)))
    (hPure : ∀ k, ∃ (x : I → ℂ) (u : U) (y : Y),
      (B k).val = (thirdPureRow x u,thirdPureRow x y))
    {r : ℕ} (hr : finrank ℂ (LinearMap.ker (higher_t0_quotient G C)) = r) :
    let Φ := (higher_t0_quotient G C).comp
      (higherJoinedTensor1552 (I:=I) (U:=U) (Y:=Y)).toLinearMap
    ∃ (xs : Fin r → I → ℂ) (ys : Fin r → U × Y) (marks : M ↪ Fin r),
      (∀ m, xs (marks m) = Pi.single (mark m) 1 ∧ ys (marks m) = (0,my m)) ∧
      Submodule.span ℂ (Set.range (fun i => xs i ⊗ₜ[ℂ] ys i)) = LinearMap.ker Φ := by
  classical
  let Q := higher_t0_quotient G C
  let E := higherJoinedTensor1552 (I:=I) (U:=U) (Y:=Y)
  let Φ := Q.comp E.toLinearMap
  let ix : Fin r ≃ K := (finCongr hr.symm).trans ((Module.finBasis ℂ (LinearMap.ker Q)).indexEquiv B)
  choose x u y hx using hPure
  let rep (k : K) : (I → ℂ) × (U × Y) :=
    if h : k ∈ Set.range emb then
      (Pi.single (mark (Classical.choose h)) 1,0,my (Classical.choose h))
    else (x k,u k,y k)
  have hRep (m : M) : rep (emb m) = (Pi.single (mark m) 1,0,my m) := by
    have hh : (emb m : K) ∈ Set.range emb := ⟨m,rfl⟩
    dsimp only [rep]
    rw [dif_pos hh,emb.injective (Classical.choose_spec hh)]
  have hE (k : K) : E ((rep k).1 ⊗ₜ[ℂ] (rep k).2) = (B k).val := by
    change higherJoinedTensor1552 _ = _
    rw [higher_joined_tensor_pure1552]
    by_cases h : k ∈ Set.range emb
    · obtain ⟨m,rfl⟩ := h
      rw [hRep,hMark,thirdPureRow_zero]
    · dsimp only [rep]
      rw [dif_neg h,hx]
  let v (l : Fin r) := (rep (ix l)).1 ⊗ₜ[ℂ] (rep (ix l)).2
  refine ⟨fun i => (rep (ix i)).1,fun i => (rep (ix i)).2,
    emb.trans ix.symm.toEmbedding,?_ ,?_⟩
  · intro m
    change (rep (ix (ix.symm (emb m)))).1 = _ ∧ (rep (ix (ix.symm (emb m)))).2 = _
    rw [ix.apply_symm_apply,hRep]
    exact ⟨rfl,rfl⟩
  · change Submodule.span ℂ (Set.range v) = LinearMap.ker Φ
    have hv : Set.range (E ∘ v) = Set.range ((LinearMap.ker Q).subtype ∘ B) := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨ix i,(hE (ix i)).symm⟩
      · rintro ⟨i,rfl⟩
        refine ⟨ix.symm i,?_⟩
        change E (v (ix.symm i)) = (B i).val
        simpa only [v,ix.apply_symm_apply] using hE i
    have hMap : (Submodule.span ℂ (Set.range v)).map E.toLinearMap = LinearMap.ker Q := by
      rw [Submodule.map_span, ← Set.range_comp, show ⇑E.toLinearMap = ⇑E from rfl,hv,
        Set.range_comp, ← Submodule.map_span,B.span_eq,Submodule.map_top,Submodule.range_subtype]
    have hKer : (LinearMap.ker Φ).map E.toLinearMap = LinearMap.ker Q := by
      ext w
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ht
      · intro hw
        refine ⟨E.symm w,LinearMap.mem_ker.mpr ?_,E.apply_symm_apply w⟩
        change Q (E (E.symm w)) = 0
        rw [E.apply_symm_apply]
        exact LinearMap.mem_ker.mp hw
    exact (Submodule.map_injective_of_injective E.injective) (hMap.trans hKer.symm)

#print axioms higher_actual_marked_tensor_roster1600
end RectangularH3.LowDeficit
