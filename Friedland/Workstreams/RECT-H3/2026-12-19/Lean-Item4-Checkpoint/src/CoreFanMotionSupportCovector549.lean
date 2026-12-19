import CoreFanMotionSupportRank297

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module
noncomputable section
variable {K H R R' V : Type*} [Field K] [Infinite K]
  [Fintype H] [Fintype R] [Fintype R'] [Fintype V] [DecidableEq V]
  {C : R → Type*} [∀ i, Fintype (C i)]

/-- Changing the label indexing and identifying vectors with their dot-product
covectors preserves the exact same physical support differential. -/
theorem support_motion_covector549
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K)
    (r : Support131 B f →ₗ[K] (R → K))
    (hr : (pairValues B f).mulVecLin.rangeRestrict.comp r = LinearMap.id)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hSupport : ∀ (Λ : Matrix H R K) (f' : Matrix ((i : R) × C i) Unit K),
      Λ.rank = Fintype.card H → (fixedPairGale B Λ).rank = (fixedPairGale B Γ).rank →
      fixedPairGale B Λ * f' = 0 → (pairValues B f').rank ≤ (pairValues B f).rank)
    (hf : fixedPairGale B Γ * f=0) (e : R' ≃ R) :
    let D := dotProductEquiv K V
    let W₀ := (pairValues B f).submatrix _root_.id e
    let P := (Support131 B f).map D.toLinearMap
    range (D.toLinearMap.comp W₀.mulVecLin)=P ∧
    ∃ dP : WordVelocity133 B Γ f →ₗ[K] (P →ₗ[K] Module.Dual K (V → K) ⧸ P),
      finrank K P = finrank K (Support131 B f) ∧
      finrank K (range dP) = finrank K (range (supportMotion133 B Γ f r)) ∧
      ∀ g (x : R' → K) (hx : D (W₀ *ᵥ x)∈P),
        dP g ⟨_,hx⟩ = P.mkQ (D (((pairValues B (asColumn133 g.val)).submatrix _root_.id e) *ᵥ x)) := by
  classical
  dsimp only
  let D := dotProductEquiv K V
  let S := Support131 B f
  let P := S.map D.toLinearMap
  let W₀ := (pairValues B f).submatrix _root_.id e
  let E := D.submoduleMap S
  let Q := Submodule.Quotient.equiv S P D rfl
  let Cg : (S →ₗ[K] ((V → K) ⧸ S)) ≃ₗ[K] (P →ₗ[K] (Module.Dual K (V → K) ⧸ P)) :=
    LinearEquiv.arrowCongr E Q
  let dP := Cg.toLinearMap.comp (supportMotion133 B Γ f r)
  have hMul (M : Matrix V R K) (x : R' → K) :
      (M.submatrix _root_.id e) *ᵥ x = M *ᵥ (x ∘ e.symm) := by
    funext i
    change (∑ j : R', M i (e j)*x j) = ∑ j : R, M i j*x (e.symm j)
    exact Fintype.sum_equiv e _ _ (fun j => by rw [e.symm_apply_apply])
  refine ⟨?_,dP,E.finrank_eq.symm,?_,?_⟩
  · have hR : range W₀.mulVecLin=S := by
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        exact ⟨x ∘ e.symm,(hMul _ x).symm⟩
      · rintro _ ⟨x,rfl⟩
        refine ⟨x ∘ e,?_⟩
        change (pairValues B f).submatrix _root_.id e *ᵥ (x ∘ e) = pairValues B f *ᵥ x
        rw [hMul,Function.comp_assoc,e.self_comp_symm,Function.comp_id]
    change range (D.toLinearMap.comp W₀.mulVecLin)=S.map D.toLinearMap
    rw [LinearMap.range_comp,hR]
  · change finrank K (range (Cg.toLinearMap.comp (supportMotion133 B Γ f r))) = _
    rw [LinearMap.range_comp,LinearEquiv.finrank_map_eq]
  · intro g x hx
    let y := x ∘ e.symm
    have hE : E ((pairValues B f).mulVecLin.rangeRestrict y) = ⟨D (W₀ *ᵥ x),hx⟩ := by
      apply Subtype.ext
      exact congrArg D (hMul _ x).symm
    have hRead := LinearMap.congr_fun (support_motion_readout133 B Γ f r hr hΓ hmax hSupport hf g) y
    change (supportMotion133 B Γ f r g) ((pairValues B f).mulVecLin.rangeRestrict y) =
      S.mkQ (wordLinear133 B g.val y) at hRead
    change dP g ⟨D (W₀ *ᵥ x),hx⟩ = _
    rw [← hE]
    let yP : S := (pairValues B f).mulVecLin.rangeRestrict y
    change Q ((supportMotion133 B Γ f r g) (E.symm (E yP))) = _
    rw [E.symm_apply_apply]
    have hRead' : (supportMotion133 B Γ f r g) yP = S.mkQ (wordLinear133 B g.val y) := hRead
    rw [hRead']
    change P.mkQ (D ((pairValues B (asColumn133 g.val)) *ᵥ y)) =
      P.mkQ (D (((pairValues B (asColumn133 g.val)).submatrix _root_.id e) *ᵥ x))
    rw [hMul]

#print axioms support_motion_covector549
end
end RectangularH3.Projective.MotionLift
