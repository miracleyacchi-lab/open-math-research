import HigherActualSamePPolynomial1624Relink1328

namespace RectangularH3.LowDeficit
open MvPolynomial Matrix

/-- In the original private-plane split, fill the anchor table with the
literal marked block differences. Unmoved owners read the zero anchor;
each moved owner reads two distinct edge labels. -/
theorem higher_actual_physical_anchor1624
    {H I J D : Type} [Fintype H] [Fintype J] [DecidableEq J] {E : ℕ}
    [AddCommGroup D] [Module ℂ D]
    (e : (((J → ℂ) × (J → ℂ)) × D) ≃ₗ[ℂ] (Fin E → ℂ))
    (root selected : H → (J → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (move : H → Bool)
    (hQSame : ∀ i x, (e.symm (selected i x)).2 = (e.symm (root i x)).2)
    (hKeep : ∀ i, move i = false → selected i = root i)
    (T : HigherCellAtom H I J E → ℂ)
    (Q : MvPolynomial (HigherCellAtom H I J E) ℂ)
    (hQ : eval T Q ≠ 0)
    (hT : ∀ i, Function.Injective
      (of fun a j => T (.inl (i,j),a) : Matrix (Fin E) J ℂ).mulVec)
    (hS : ∀ i, Function.Injective (selected i))
    (hRange : ∀ i, LinearMap.range (selected i) =
      LinearMap.range (of fun a j => T (.inl (i,j),a) : Matrix (Fin E) J ℂ).mulVecLin) :
    let M := {i : H // move i = true}
    let V := Unit ⊕ (M ⊕ M)
    let anchor : V := .inl ()
    let edge : M ⊕ M → V := Sum.inr
    let l : H → V := fun i => if hi : move i = true then edge (.inl ⟨i,hi⟩) else anchor
    let r : H → V := fun i => if hi : move i = true then edge (.inr ⟨i,hi⟩) else anchor
    let L := LinearMap.toMatrix' (e.toLinearMap.comp
      ((LinearMap.inl ℂ _ D).comp (LinearMap.inl ℂ (J → ℂ) (J → ℂ))))
    let R := LinearMap.toMatrix' (e.toLinearMap.comp
      ((LinearMap.inl ℂ _ D).comp (LinearMap.inr ℂ (J → ℂ) (J → ℂ))))
    ∃ (c : V × J × J → ℂ) (F : MvPolynomial (HigherScalarCell1600 H I E) ℂ)
      (g : H → (J → ℂ) ≃ₗ[ℂ] (J → ℂ)),
      (∀ i j, c (anchor,i,j) = 0) ∧
      (∀ q, (((higherEdgeAffineTable (fun _ : M ⊕ M => anchor) edge
          (fun _ => 0) q).map (eval c)).charpoly).Separable) ∧
      F ≠ 0 ∧
      ∀ s, eval s F = eval (fun (q,a) => match q with
        | .inl (i,j) => ∑ t, (LinearMap.toMatrix' (root i) +
            L * (of fun u v => c (l i,u,v)) + R * (of fun u v => c (r i,u,v))) a t *
            g i (Pi.single j 1) t
        | .inr k => s (k,a)) Q := by
  classical
  dsimp only
  let M := {i : H // move i = true}
  let V := Unit ⊕ (M ⊕ M)
  let anchor : V := .inl ()
  let l : H → V := fun i => if hi : move i = true then .inr (.inl ⟨i,hi⟩) else anchor
  let r : H → V := fun i => if hi : move i = true then .inr (.inr ⟨i,hi⟩) else anchor
  let Y := J → ℂ
  let E₀ := Fin E → ℂ
  let liftL : Y →ₗ[ℂ] E₀ := e.toLinearMap.comp
    ((LinearMap.inl ℂ _ D).comp (LinearMap.inl ℂ Y Y))
  let liftR : Y →ₗ[ℂ] E₀ := e.toLinearMap.comp
    ((LinearMap.inl ℂ _ D).comp (LinearMap.inr ℂ Y Y))
  let A (i : M) := ((LinearMap.fst ℂ Y Y).comp (LinearMap.fst ℂ (Y × Y) D)).comp
    (e.symm.toLinearMap.comp (selected i - root i))
  let C (i : M) := ((LinearMap.snd ℂ Y Y).comp (LinearMap.fst ℂ (Y × Y) D)).comp
    (e.symm.toLinearMap.comp (selected i - root i))
  let c₀ : V × J × J → ℂ := fun (v,t,j) => match v with
    | .inl _ => 0
    | .inr (.inl i) => LinearMap.toMatrix' (A i) t j
    | .inr (.inr i) => LinearMap.toMatrix' (C i) t j
  have hExact (i : H) :
      LinearMap.toMatrix' (root i) +
          LinearMap.toMatrix' liftL * (of fun t j => c₀ (l i,t,j)) +
          LinearMap.toMatrix' liftR * (of fun t j => c₀ (r i,t,j)) =
        LinearMap.toMatrix' (selected i) := by
    by_cases hi : move i = true
    · let u : M := ⟨i,hi⟩
      have h1 : (of fun t j => c₀ (l i,t,j)) = LinearMap.toMatrix' (A u) := by
        ext t j
        simp [l,hi,c₀,u]
      have h2 : (of fun t j => c₀ (r i,t,j)) = LinearMap.toMatrix' (C u) := by
        ext t j
        simp [r,hi,c₀,u]
      rw [h1,h2]
      apply (Matrix.toLin').injective
      rw [map_add,map_add,Matrix.toLin'_mul,Matrix.toLin'_mul]
      simp only [Matrix.toLin'_toMatrix']
      apply LinearMap.ext
      intro x
      change root i x + e ((A u x,0),0) + e ((0,C u x),0) = selected i x
      have hd : e.symm (selected i x - root i x) = ((A u x,C u x),0) := by
        refine Prod.ext rfl ?_
        rw [map_sub]
        change (e.symm (selected i x)).2 - (e.symm (root i x)).2 = 0
        rw [hQSame,sub_self]
      rw [add_assoc,← map_add]
      change root i x + e ((A u x + 0,0 + C u x),0+0) = selected i x
      rw [add_zero,zero_add,zero_add,← hd,e.apply_symm_apply,add_comm (root i x),sub_add_cancel]
    · have hf : move i = false := Bool.eq_false_of_not_eq_true hi
      rw [hKeep i hf]
      have hz : (of fun (_ _ : J) => (0 : ℂ)) = 0 := rfl
      simp [l,r,hi,c₀,anchor,hz]
  exact higher_actual_anchored_original_test1624 (fun i => LinearMap.toMatrix' (root i))
    (LinearMap.toMatrix' liftL) (LinearMap.toMatrix' liftR) l r
    (fun _ : M ⊕ M => anchor) Sum.inr (fun _ h => by dsimp only [anchor] at h; cases h) anchor (fun _ => 0)
    T Q hQ c₀ (fun _ _ => rfl) hT
    (fun i => by
      rw [hExact]
      intro x y hxy
      apply hS i
      simpa only [LinearMap.toMatrix'_mulVec] using hxy)
    (fun i => by
      rw [hExact]
      change LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' (selected i))) = _
      rw [Matrix.toLin'_toMatrix']
      exact hRange i)

#print axioms higher_actual_physical_anchor1624
end RectangularH3.LowDeficit
