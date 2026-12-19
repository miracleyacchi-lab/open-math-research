import CoreFanMotionSupportCovector549

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module
noncomputable section
variable {K H R R' V : Type*} [Field K] [Infinite K]
  [Fintype H] [Fintype R] [Fintype R'] [Fintype V] [DecidableEq V]
  {C : R → Type*} [∀ i, Fintype (C i)]

/-- Changing the label indexing and identifying vectors with their dot-product
covectors preserves the exact same physical support differential. -/
theorem support_motion_covector_rank550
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
    (hf : fixedPairGale B Γ * f=0) (e : R' ≃ R)
    (ν w c : ℕ) (hw : w≤finrank K (Support131 B f))
    (hc : Fintype.card H≤Fintype.card R)
    (hC : Fintype.card R-Fintype.card H=c)
    (hN : finrank K (ker (fixedPairGale B Γ).mulVecLin)=ν)
    (hFibres : ∀ i, finrank K ((Support131 B f).comap (pairFrame133 B i)) =
      finrank K (Support131 B f)-w) :
    let D := dotProductEquiv K V
    let W₀ := (pairValues B f).submatrix _root_.id e
    let P := (Support131 B f).map D.toLinearMap
    range (D.toLinearMap.comp W₀.mulVecLin)=P ∧
    ∃ dP : WordVelocity133 B Γ f →ₗ[K] (P →ₗ[K] Module.Dual K (V → K) ⧸ P),
      finrank K (range dP) + c*finrank K P = ν+Fintype.card R*w ∧
      ∀ g (x : R' → K) (hx : D (W₀ *ᵥ x)∈P),
        dP g ⟨_,hx⟩ = P.mkQ (D (((pairValues B (asColumn133 g.val)).submatrix _root_.id e) *ᵥ x)) := by
  obtain ⟨hP,dP,hDim,hRank,hRead⟩ := support_motion_covector549 B Γ f r hr hΓ hmax hSupport hf e
  refine ⟨hP,dP,?_,hRead⟩
  have h := actual_support_rank297 B Γ f r hr hΓ hmax hSupport hf w hw hc hFibres
  rwa [hC,hN,← hDim,← hRank] at h

#print axioms support_motion_covector_rank550
end
end RectangularH3.Projective.MotionLift
