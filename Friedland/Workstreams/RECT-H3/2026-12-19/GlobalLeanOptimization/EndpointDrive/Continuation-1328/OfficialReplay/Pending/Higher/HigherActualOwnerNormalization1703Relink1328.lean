import HigherActualJoinedTensor1552Relink1328

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- Literal row relabelling of the joined original quotient. The old marks
and both components of every old pure product are preserved by this one
transport; no two independently selected bases enter the normalization. -/
theorem higher_actual_normalized_owner_basis1703
    {A H I K U Y W : Type} [Fintype A] [Fintype H] [Fintype I] [DecidableEq A]
    [DecidableEq (H ⊕ I)]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (marks : H ↪ A) (e : H ⊕ I ≃ A) (he : ∀ h, e (.inl h) = marks h)
    (G : A → U →ₗ[ℂ] W) (C : A → Y →ₗ[ℂ] W)
    (hG : Function.Surjective (higher_t0_quotient G C))
    (B : Basis K ℂ (LinearMap.ker (higher_t0_quotient G C)))
    (emb : H ↪ K) (my : H → Y)
    (hMark : ∀ m, (B (emb m)).val =
      (0,thirdPureRow (Pi.single (marks m) 1) (my m)))
    (hPure : ∀ t, ∃ (x : A → ℂ) (u : U) (y : Y),
      (B t).val = (thirdPureRow x u,thirdPureRow x y)) :
    let Q := higher_t0_quotient (G ∘ e) (C ∘ e)
    Function.Surjective Q ∧ ∃ B' : Basis K ℂ (LinearMap.ker Q),
      (∀ m, (B' (emb m)).val =
        (0,thirdPureRow (Pi.single (.inl m) 1) (my m))) ∧
      (∀ t, ∃ (x : H ⊕ I → ℂ) (u : U) (y : Y),
        (B' t).val = (thirdPureRow x u,thirdPureRow x y)) := by
  classical
  dsimp only
  let P := higher_t0_quotient G C
  let Q := higher_t0_quotient (G ∘ e) (C ∘ e)
  let α := (LinearEquiv.funCongrLeft ℂ U e).prodCongr (LinearEquiv.funCongrLeft ℂ Y e)
  have hh (p : (A → U) × (A → Y)) : Q (α p) = P p := by
    have hU : higherRowSum (G ∘ e) ((α p).1) = higherRowSum G p.1 := by
      simp only [higherRowSum,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
      change (∑ i, G (e i) (p.1 (e i))) = ∑ i, G i (p.1 i)
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hY : higherRowSum (C ∘ e) ((α p).2) = higherRowSum C p.2 := by
      simp only [higherRowSum,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
      change (∑ i, C (e i) (p.2 (e i))) = ∑ i, C i (p.2 i)
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    change higherRowSum (G ∘ e) ((α p).1) + higherRowSum (C ∘ e) ((α p).2) = _
    rw [hU,hY]
    rfl
  have hk (p : (A → U) × (A → Y)) : α p ∈ LinearMap.ker Q ↔ p ∈ LinearMap.ker P := by
    simp only [LinearMap.mem_ker,hh]
  let β : LinearMap.ker P ≃ₗ[ℂ] LinearMap.ker Q :=
    { toFun := fun p => ⟨α p.val,(hk p.val).mpr p.property⟩
      invFun := fun q => ⟨α.symm q.val,(hk (α.symm q.val)).mp
        (by rw [α.apply_symm_apply]; exact q.property)⟩
      left_inv := fun p => Subtype.ext (α.symm_apply_apply p.val)
      right_inv := fun q => Subtype.ext (α.apply_symm_apply q.val)
      map_add' := fun x y => Subtype.ext (map_add α x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul α c x.val) }
  let B' := B.map β
  have hval (t : K) : (B' t).val = α (B t).val := rfl
  have hp (x : A → ℂ) (u : U) (y : Y) :
      α (thirdPureRow x u,thirdPureRow x y) =
        (thirdPureRow (x ∘ e) u,thirdPureRow (x ∘ e) y) := rfl
  have hs (m : H) : (Pi.single (marks m) 1 : A → ℂ) ∘ e = Pi.single (.inl m) 1 := by
    funext j
    simp only [Function.comp_apply,Pi.single_apply,← he,e.injective.eq_iff]
  refine ⟨?_,B',?_ ,?_⟩
  · intro v
    obtain ⟨p,hp⟩ := hG v
    exact ⟨α p,(hh p).trans hp⟩
  · intro m
    rw [hval,hMark]
    have hz : (0 : A → U) = thirdPureRow (Pi.single (marks m) 1) 0 :=
      (thirdPureRow_zero _).symm
    rw [hz,hp,hs,thirdPureRow_zero]
  · intro t
    obtain ⟨x,u,y,hxy⟩ := hPure t
    exact ⟨x ∘ e,u,y,by rw [hval,hxy,hp]⟩

#print axioms higher_actual_normalized_owner_basis1703
end RectangularH3.LowDeficit
