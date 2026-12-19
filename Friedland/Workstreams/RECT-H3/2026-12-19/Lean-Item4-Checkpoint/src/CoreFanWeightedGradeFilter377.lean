import CoreFanWeightedGrade375
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Apply the per-grade lower bound to the projection of the original
tensor submodule. Right-exactness identifies the exact next filtration
term; the projected contact tensor is not a fresh subspace. -/
namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
open scoped TensorProduct

theorem fan_weighted_grade_filter377
    {K V S P O : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (M : Submodule K (V ⊗[K] S)) (next : Submodule K V)
    (Jp : P → Submodule K S) (Jo : O → Submodule K S)
    (U : O → Submodule K V) (d : ℕ)
    (hU : ∀ o, d≤finrank K ((U o).map next.mkQ))
    (hSpan : (⨆ p, Jp p) ⊔ (⨆ o, Jo o) = ⊤)
    (hPre : ∀ (p : P) (v : V) (y : Jp p), v ⊗ₜ[K] (y:S) ∈ M)
    (hOut : ∀ (o : O) (v : U o) (y : Jo o), (v:V) ⊗ₜ[K] (y:S) ∈ M) :
    let D := ⨆ p, Jp p
    finrank K (V ⧸ next)*finrank K D+d*finrank K (S ⧸ D) +
      finrank K ↥(M ⊓ range (next.subtype.rTensor S)) ≤ finrank K M := by
  let q := next.mkQ.rTensor S
  let N := M.map q
  have hpre' (p : P) (v : V ⧸ next) (y : Jp p) : v ⊗ₜ[K] (y:S) ∈ N := by
    obtain ⟨u,rfl⟩ := next.mkQ_surjective v
    exact ⟨u ⊗ₜ[K] (y:S),hPre p u y,rfl⟩
  have hout' (o : O) (v : (U o).map next.mkQ) (y : Jo o) :
      (v : V ⧸ next) ⊗ₜ[K] (y:S) ∈ N := by
    obtain ⟨s,hs,he⟩ := v.property
    exact ⟨s ⊗ₜ[K] (y:S),hOut o ⟨s,hs⟩ y,by rw [← he]; rfl⟩
  have hlower := fan_weighted_grade_from_planes375 N Jp Jo _ d hU hSpan hpre' hout'
  have hNull := (q.domRestrict M).finrank_range_add_finrank_ker
  have hRange : range (q.domRestrict M)=N := by
    change range (q.comp M.subtype) = M.map q
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hk : ker (q.domRestrict M)=(M ⊓ range (next.subtype.rTensor S)).comap M.subtype := by
    dsimp [q]
    rw [LinearMap.ker_domRestrict,rTensor_mkQ]
    ext v
    exact ⟨fun hv => ⟨v.property,hv⟩,fun hv => hv.2⟩
  rw [hRange,hk,
    (Submodule.comapSubtypeEquivOfLe (show (M ⊓ range (next.subtype.rTensor S)) ≤ M
      from inf_le_left)).finrank_eq] at hNull
  dsimp only at hlower ⊢
  omega

#print axioms fan_weighted_grade_filter377
end RectangularH3.FortyEight.SmallWide
