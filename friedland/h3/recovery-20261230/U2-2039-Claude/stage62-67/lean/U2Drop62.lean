import DuetU2.IntBasisVec
open RectangularH3.DuetU2 Submodule Module Finset
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 50000
variable {ι:Type} {c k l:ℕ}

/-- Fix the projected third vectors arbitrarily outside the two dropped blocks.
    Assign a coordinate vector to each dropped point. -/
theorem drop62 (A:Set ι) [Fintype A] (h:c=Fintype.card A+l)
    (ζ:ι→Fin l→ℂ) (zero:∀i,i∈A→ζ i=0):
    ∃ (z:ι→Fin c→ℂ) (Q:Matrix (Fin l) (Fin c) ℂ), Function.Surjective Q.mulVec ∧
      (∀ v,Q.mulVec v=0 → v∈span ℂ (z '' A)) ∧ ∀i,Q.mulVec (z i)=ζ i :=by
  classical
  let e:A ⊕ Fin l ≃ Fin c:=Fintype.equivOfCardEq (by simp [h])
  let L:(Fin c→ℂ)→ₗ[ℂ](Fin l→ℂ):=
    {toFun:=fun v j=>v (e (.inr j))
     map_add':=by intros;rfl
     map_smul':=by intros;rfl}
  let S:(Fin l→ℂ)→Fin c→ℂ:=fun x j=>Sum.elim (fun _=>0) x (e.symm j)
  have ls (x:Fin l→ℂ):L (S x)=x:=by
    funext j
    change S x (e (.inr j))=x j
    simp [S]
  let z:ι→Fin c→ℂ:=fun i=>if hi:i∈A then Pi.single (e (.inl ⟨i,hi⟩)) 1 else S (ζ i)
  refine ⟨z,LinearMap.toMatrix' L,?_,?_,?_⟩
  · intro x
    exact ⟨S x,by rw [LinearMap.toMatrix'_mulVec,ls]⟩
  · intro v hv
    rw [LinearMap.toMatrix'_mulVec] at hv
    have decomp:v=∑ i:A,v (e (.inl i)) • z i.val:=by
      funext j
      obtain ⟨(i|t),rfl⟩:=e.surjective j
      · rw [Finset.sum_apply,Finset.sum_eq_single i]
        · simp [z,i.property]
        · intro u _ ne
          simp [z,u.property,Ne.symm ne]
        simp
      have vz:v (e (.inr t))=0:=congrFun hv t
      rw [vz,Finset.sum_apply]
      symm
      apply Finset.sum_eq_zero
      intro u _
      simp [z,u.property]
    rw [decomp]
    exact sum_mem fun i _=>smul_mem _ _ (Submodule.subset_span ⟨i.val,i.property,rfl⟩)
  intro i
  rw [LinearMap.toMatrix'_mulVec]
  by_cases hi:i∈A
  · rw [zero i hi]
    funext t
    change z i (e (.inr t))=0
    simp [z,hi]
  simp only [z,dif_neg hi,ls]

theorem proj62 (U:Submodule ℂ (Fin c→ℂ)) (hk:finrank ℂ U+k=c):
    ∃ P:Matrix (Fin k) (Fin c) ℂ,Function.Surjective P.mulVec ∧
      ∀ v,P.mulVec v=0 ↔ v∈U:=by
  have hd:=Submodule.finrank_quotient_add_finrank U
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  have eq:k=finrank ℂ ((Fin c→ℂ) ⧸ U):=by omega
  subst k
  exact ⟨quotMat U,quotMat_surjective U,quotMat_mulVec_eq_zero U⟩
#print axioms drop62
#print axioms proj62
end
end RectangularH3.U2Jan
