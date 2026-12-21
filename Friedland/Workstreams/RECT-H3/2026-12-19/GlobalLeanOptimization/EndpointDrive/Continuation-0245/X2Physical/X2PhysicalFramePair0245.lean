import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k E E' : Type*} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup E'] [Module k E'] [FiniteDimensional k E] [FiniteDimensional k E']

noncomputable def disjointPairSum0245 (S T : Submodule k E) (h : Disjoint S T) :
    (S × T) ≃ₗ[k] (S ⊔ T : Submodule k E) := by
  let f := S.subtype.coprod T.subtype
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    have hd : Disjoint (LinearMap.range S.subtype) (LinearMap.range T.subtype) := by simpa using h
    rw [ker_coprod_of_disjoint_range _ _ hd, ker_subtype, ker_subtype, prod_bot]
  have hR : LinearMap.range f = S ⊔ T := by
    simp [f,LinearMap.range_coprod]
  exact (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hR)

@[simp] theorem disjointPairSum_apply_0245
    (S T : Submodule k E) (h : Disjoint S T) (a : S) (b : T) :
    (disjointPairSum0245 S T h (a,b) : E) = (a:E) + (b:E) := rfl

/-- Two labelled subspaces are transported together to actual owner
intersections. No independent change of basis for the two constraints. -/
theorem physical_owner_pair_frame_0245
    (W N : Submodule k E) (U V : Submodule k E')
    (hWN : Disjoint W N) (hUV : Disjoint U V)
    (hW : finrank k W = finrank k U) (hN : finrank k N = finrank k V)
    (hM : finrank k E = finrank k E') :
    ∃ Ψ : E ≃ₗ[k] E', W.map Ψ.toLinearMap = U ∧ N.map Ψ.toLinearMap = V := by
  let a : W ≃ₗ[k] U := LinearEquiv.ofFinrankEq W U hW
  let b : N ≃ₗ[k] V := LinearEquiv.ofFinrankEq N V hN
  let f := (disjointPairSum0245 W N hWN).symm.trans
    ((LinearEquiv.prodCongr a b).trans (disjointPairSum0245 U V hUV))
  obtain ⟨T,hT⟩ := Submodule.exists_isCompl (W ⊔ N)
  obtain ⟨T',hT'⟩ := Submodule.exists_isCompl (U ⊔ V)
  let e := (W ⊔ N : Submodule k E).prodEquivOfIsCompl T hT
  let e' := (U ⊔ V : Submodule k E').prodEquivOfIsCompl T' hT'
  have he := LinearEquiv.finrank_eq e
  have he' := LinearEquiv.finrank_eq e'
  have hf := LinearEquiv.finrank_eq f
  rw [Module.finrank_prod] at he he'
  have hC : finrank k T = finrank k T' := by omega
  let Ψ := e.symm.trans ((LinearEquiv.prodCongr f (LinearEquiv.ofFinrankEq T T' hC)).trans e')
  have hA (w : W) : Ψ w = (a w:E') := by
    have h1 : e.symm w = (disjointPairSum0245 W N hWN (w,0),0) := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      change (w:E) = ((disjointPairSum0245 W N hWN (w,0) : W ⊔ N) : E) + 0
      simp
    change e' ((LinearEquiv.prodCongr f (LinearEquiv.ofFinrankEq T T' hC)) (e.symm w)) = _
    rw [h1]
    change ((f (disjointPairSum0245 W N hWN (w,0)) : U ⊔ V):E') +
      ((LinearEquiv.ofFinrankEq T T' hC) (0:T) : E') = _
    simp [f]
  have hB (n : N) : Ψ n = (b n:E') := by
    have h1 : e.symm n = (disjointPairSum0245 W N hWN (0,n),0) := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      change (n:E) = ((disjointPairSum0245 W N hWN (0,n) : W ⊔ N) : E) + 0
      simp
    change e' ((LinearEquiv.prodCongr f (LinearEquiv.ofFinrankEq T T' hC)) (e.symm n)) = _
    rw [h1]
    change ((f (disjointPairSum0245 W N hWN (0,n)) : U ⊔ V):E') +
      ((LinearEquiv.ofFinrankEq T T' hC) (0:T) : E') = _
    simp [f]
  refine ⟨Ψ,?_,?_⟩
  · apply le_antisymm
    · rintro y ⟨x,hx,rfl⟩
      exact (hA ⟨x,hx⟩).symm ▸ (a ⟨x,hx⟩).2
    · intro y hy
      obtain ⟨x,hx⟩ := a.surjective ⟨y,hy⟩
      exact ⟨x,x.2,(hA x).trans (congrArg Subtype.val hx)⟩
  · apply le_antisymm
    · rintro y ⟨x,hx,rfl⟩
      exact (hB ⟨x,hx⟩).symm ▸ (b ⟨x,hx⟩).2
    · intro y hy
      obtain ⟨x,hx⟩ := b.surjective ⟨y,hy⟩
      exact ⟨x,x.2,(hB x).trans (congrArg Subtype.val hx)⟩

end RectangularH3.X2
#print axioms RectangularH3.X2.physical_owner_pair_frame_0245
