import HigherActualSpareLabels1522Relink1328

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- Terminal horizontal bank on the exact labels used by the scalar join.
The reserved row `i` and prescribed source slot `j` retain their literal
labels through transport of the full row-sum kernel. -/
theorem higher_actual_spare_row_sum1522
    {I : Type u} {J : Type (max v z)} {Y : Type z} {W : Type t}
    [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (F : I → Y →ₗ[ℂ] W) (S : ℕ → Type v)
    (owner : ∀ n, S n → I) (vec : ∀ n, S n → Y)
    (n : ℕ) (hv : ∀ i < n, LinearIndependent ℂ (vec i)) (scale : ℂ)
    (core : Basis J ℂ (LinearMap.ker (higherRowSum F)))
    (hpure : ∀ j, ∃ (x : I → ℂ) (y : Y), (core j).val = thirdPureRow x y) :
    ∃ G : I ⊕ Fin n → Y →ₗ[ℂ] W,
      (∀ i, G (.inl i) = F i) ∧
      (∀ (i : Fin n) (j : S i.val),
        G (.inr i) (vec i.val j) = scale • F (owner i.val j) (vec i.val j)) ∧
      ∃ (K : Type (max v z)) (B : Basis K ℂ (LinearMap.ker (higherRowSum G))),
        ∀ j, ∃ (x : I ⊕ Fin n → ℂ) (y : Y), (B j).val = thirdPureRow x y := by
  obtain ⟨T,hT,hSlot,K,A,hA⟩ := higher_actual_all_spare_core1522 F S owner vec n hv scale core hpure
  obtain ⟨e,hl,hr⟩ := higher_actual_spare_labels1522 I n
  let G := T ∘ e
  let E : (actualSpareRows I n → Y) ≃ₗ[ℂ] ((I ⊕ Fin n) → Y) :=
    { toFun := fun u => u ∘ e
      invFun := fun u => u ∘ e.symm
      left_inv := by intro u; funext i; exact congrArg u (e.apply_symm_apply i)
      right_inv := by intro u; funext i; exact congrArg u (e.symm_apply_apply i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsum (u : actualSpareRows I n → Y) : higherRowSum G (E u) = higherRowSum T u := by
    simp only [higherRowSum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    exact e.sum_comp (fun i => T i (u i))
  have hker : (LinearMap.ker (higherRowSum T)).map E.toLinearMap =
      LinearMap.ker (higherRowSum G) := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact LinearMap.mem_ker.mpr ((hsum u).trans (LinearMap.mem_ker.mp hu))
    · intro h
      refine ⟨E.symm z,LinearMap.mem_ker.mpr ?_,E.apply_symm_apply z⟩
      rw [← hsum,E.apply_symm_apply]
      exact LinearMap.mem_ker.mp h
  let k := (E.submoduleMap (LinearMap.ker (higherRowSum T))).trans (LinearEquiv.ofEq _ _ hker)
  refine ⟨G,fun i => ?_,fun i j => ?_,K,A.map k,?_⟩
  · change T (e (.inl i)) = F i
    rw [hl,hT]
  · change T (e (.inr i)) (vec i.val j) = _
    rw [hr,hSlot]
  · intro j
    obtain ⟨x,y,h⟩ := hA j
    refine ⟨x ∘ e,y,?_⟩
    rw [Basis.map_apply]
    change ((A j).val ∘ e) = _
    exact congrArg (fun f => f ∘ e) h

#print axioms higher_actual_spare_row_sum1522
end RectangularH3.LowDeficit
