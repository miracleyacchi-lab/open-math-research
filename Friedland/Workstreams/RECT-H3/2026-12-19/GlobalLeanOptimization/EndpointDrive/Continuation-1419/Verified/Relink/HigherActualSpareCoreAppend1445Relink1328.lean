import HigherActualSpareCoreBasis1445Relink1328
import HigherActualPureCoreAppend1159Relink1328

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- Add one actual spare in the horizontal record. All assigned slots
may have different old owners; unassigned basis vectors contribute the
unmodified coordinate products. This is the pure-core input to the
subsequent scalar join. -/
theorem higher_actual_spare_core_append1445
    {I J S Y W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    (F : I → Y →ₗ[ℂ] W) (owner : S → I)
    (v : S → Y) (hv : LinearIndependent ℂ v) (scale : ℂ)
    (core : Basis J ℂ (LinearMap.ker (higherRowSum F)))
    (pure : ∀ j, ∃ (x : I → ℂ) (y : Y), (core j).val = thirdPureRow x y) :
    ∃ G : Y →ₗ[ℂ] W,
      (∀ j, G (v j) = scale • F (owner j) (v j)) ∧
      ∃ B : Basis (J ⊕ (S ⊕ Basis.sumExtendIndex hv)) ℂ
        (LinearMap.ker (higherRowSum (Sum.elim F (fun _ : Unit => G)))),
        ∀ j, ∃ (x : I ⊕ Unit → ℂ) (y : Y), (B j).val = thirdPureRow x y := by
  classical
  obtain ⟨B,G,hB,hG,hZero⟩ := higher_actual_spare_core_basis1445 v hv (F ∘ owner) scale
  let G' : I ⊕ Unit → Y →ₗ[ℂ] W := Sum.elim F (fun _ => G)
  let Q := higherRowSum F
  let u : (S ⊕ Basis.sumExtendIndex hv) → (I → Y) :=
    Sum.elim (fun j => (Pi.single (owner j) (scale • v j) : I → Y)) (fun _ : Basis.sumExtendIndex hv => 0)
  let old := B.constr ℂ u
  have hsingle (i : I) (y : Y) : Q (Pi.single i y) = F i y := by
    simp [Q,higherRowSum,LinearMap.sum_apply,Pi.single_apply,apply_ite]
  have hOld : Q.comp old = G := by
    apply B.ext
    intro j
    change Q (old (B j)) = G (B j)
    rw [Basis.constr_basis]
    rcases j with j|j
    · change Q (Pi.single (owner j) (scale • v j)) = G (B (.inl j))
      rw [hsingle,map_smul,hB,hG]; rfl
    · change Q 0 = G (B (.inr j))
      rw [map_zero,hZero]
  let L := Q.comp (LinearMap.fst ℂ (I → Y) Y +
    (old + (0 : Y →ₗ[ℂ] (I → Y)).comp (0 : Module.End ℂ Y)).comp
      (LinearMap.snd ℂ (I → Y) Y))
  let split : ((I → Y) × Y) ≃ₗ[ℂ] ((I ⊕ Unit) → Y) :=
    { toFun := fun p => Sum.elim p.1 (fun _ => p.2)
      invFun := fun f => (f ∘ Sum.inl,f (.inr ()))
      left_inv := fun _ => rfl
      right_inv := by intro f; funext i; rcases i with i|⟨⟩ <;> rfl
      map_add' := by intro _ _; funext i; cases i <;> rfl
      map_smul' := by intro _ _; funext i; cases i <;> rfl }
  have hsum (p : (I → Y) × Y) : higherRowSum G' (split p) = L p := by
    change higherRowSum G' (Sum.elim p.1 (fun _ => p.2)) = Q (p.1 + (old p.2 + 0))
    rw [add_zero,map_add,show Q (old p.2) = G p.2 from LinearMap.congr_fun hOld p.2]
    simp only [G',Q,higherRowSum,LinearMap.sum_apply,LinearMap.comp_apply,
      LinearMap.add_apply,LinearMap.proj_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
  have hker : (LinearMap.ker L).map split.toLinearMap = LinearMap.ker (higherRowSum G') := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact LinearMap.mem_ker.mpr ((hsum p).trans (LinearMap.mem_ker.mp hp))
    · intro h
      refine ⟨split.symm z,LinearMap.mem_ker.mpr ?_,split.apply_symm_apply z⟩
      rw [← hsum,split.apply_symm_apply]
      exact LinearMap.mem_ker.mp h
  let e := (split.submoduleMap (LinearMap.ker L)).trans (LinearEquiv.ofEq _ _ hker)
  have he (p : LinearMap.ker L) : (e p).val = split p.val := rfl
  obtain ⟨N,ho,hn⟩ := higher_one_block_product_basis Q old 0 0 core B 0
    (fun j => by simp)
  refine ⟨G,hG,N.map e,?_⟩
  intro j
  rw [Basis.map_apply,he]
  rcases j with j|j
  · obtain ⟨x,y,hy⟩ := pure j
    refine ⟨Sum.elim x (fun _ => 0),y,?_⟩
    rw [ho,hy]
    funext k
    rcases k with k|⟨⟩
    · rfl
    · exact (zero_smul ℂ y).symm
  · rw [hn]
    have hj : old (B j) = u j := B.constr_basis ℂ _ j
    simp only [Pi.zero_apply,zero_smul,sub_zero,hj]
    rcases j with j|j
    · refine ⟨Sum.elim (fun i => if i=owner j then -scale else 0) (fun _ => 1),v j,?_⟩
      funext i
      rcases i with i|⟨⟩
      · change -((Pi.single (owner j) (scale • v j) : I → Y) i) = _
        by_cases h : i=owner j <;> simp [thirdPureRow,h]
      · exact (hB j).trans (one_smul ℂ (v j)).symm
    · refine ⟨Sum.elim (fun _ => 0) (fun _ => 1),B (.inr j),?_⟩
      funext i
      rcases i with i|⟨⟩
      · change -(0 : Y) = (0 : ℂ) • B (.inr j)
        simp
      · change B (.inr j) = (1 : ℂ) • B (.inr j)
        simp

#print axioms higher_actual_spare_core_append1445
end RectangularH3.LowDeficit
