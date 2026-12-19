import CoreFanTransportedPhysicalCovector602
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
open Kronecker
noncomputable section

def pairFrameEquiv608 {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ)
    (ha : IsUnit A.det) (hb : IsUnit B.det) :
    (Fin a × Fin b → ℂ) ≃ₗ[ℂ] (Fin a × Fin b → ℂ) := by
  let F := pairFrameAction585 A B
  let G := pairFrameAction585 A⁻¹ B⁻¹
  have hg : F.comp G=LinearMap.id := by
    change (A⊗ₖB).mulVecLin.comp (A⁻¹⊗ₖB⁻¹).mulVecLin = _
    rw [← Matrix.mulVecLin_mul,← Matrix.mul_kronecker_mul,Matrix.mul_nonsing_inv _ ha,
      Matrix.mul_nonsing_inv _ hb,Matrix.one_kronecker_one,Matrix.mulVecLin_one]
  have hf : G.comp F=LinearMap.id := by
    change (A⁻¹⊗ₖB⁻¹).mulVecLin.comp (A⊗ₖB).mulVecLin = _
    rw [← Matrix.mulVecLin_mul,← Matrix.mul_kronecker_mul,Matrix.nonsing_inv_mul _ ha,
      Matrix.nonsing_inv_mul _ hb,Matrix.one_kronecker_one,Matrix.mulVecLin_one]
  exact LinearEquiv.ofBijective F ⟨(show Function.LeftInverse G F from LinearMap.congr_fun hf).injective, (show Function.RightInverse G F from LinearMap.congr_fun hg).surjective⟩

theorem pinned_frame_radial_exact608 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (t : HigherGramExtra565 J c r → ℂ) (z : HigherPinnedAmbient571 p s k d r E → ℂ) :
    let x := higherGramExtension565 e₁ e₂ t z
    let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
    let G := pairFrameAction585 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    (rawRadialSpan313 (x ∘ Sum.inl)).map G=rawRadialSpan313 (y ∘ Sum.inl) := by
  dsimp only
  let x := higherGramExtension565 e₁ e₂ t z
  let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
  let G := pairFrameAction585 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
  have h (i : Fin r) : G (literalRadial302 (x ∘ Sum.inl) i)=literalRadial302 (y ∘ Sum.inl) i := by
    unfold G literalRadial302
    obtain ⟨hx,hy⟩ := pinned_frame_pair_arms585 e₁ e₂ A₁ A₂ t z i
    rw [pair_frame_rank_one585,← hx,← hy]
  change (Submodule.span ℂ (Set.range (literalRadial302 (x ∘ Sum.inl)))).map G =
    Submodule.span ℂ (Set.range (literalRadial302 (y ∘ Sum.inl)))
  rw [Submodule.map_span,← Set.range_comp]
  rw [show G ∘ literalRadial302 (x ∘ Sum.inl)=literalRadial302 (y ∘ Sum.inl) from funext h]

/-- Carry the actual physical quotient to the true Gram frame. Its
kernel is exactly the transported radical, and its values are in the
same physical record coordinates. -/
theorem transported_pinned_quotient608 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (t : HigherGramExtra565 J c r → ℂ) (z : HigherPinnedAmbient571 p s k d r E → ℂ)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)).det)) :
    let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
    let M := pinnedHigherQuotient583 e₁ e₂ e z
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N := M.comp G.symm.toLinearMap
    Function.Surjective N ∧ ker N=rawRadialSpan313 (y ∘ Sum.inl) ∧
      N.comp G.toLinearMap=M := by
  dsimp only
  let x := higherGramExtension565 e₁ e₂ t z
  let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
  let M := pinnedHigherQuotient583 e₁ e₂ e z
  let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
  let N := M.comp G.symm.toLinearMap
  obtain ⟨hs,hk⟩ := higher_gram_actual_radial_quotient567 e₁ e₂ e t z hA
  have hk' : ker M=rawRadialSpan313 (x ∘ Sum.inl) := hk
  have hMap : (rawRadialSpan313 (x ∘ Sum.inl)).map G.toLinearMap=rawRadialSpan313 (y ∘ Sum.inl) :=
    pinned_frame_radial_exact608 e₁ e₂ A₁ A₂ t z
  refine ⟨hs.comp G.symm.surjective,?_,?_⟩
  · change ker N=rawRadialSpan313 (y ∘ Sum.inl)
    rw [show N=M.comp G.symm.toLinearMap from rfl,LinearMap.ker_comp,hk',← hMap]
    ext u
    constructor
    · intro hu
      exact ⟨G.symm u,hu,G.apply_symm_apply u⟩
    · rintro ⟨v,hv,rfl⟩
      change G.symm (G v)∈rawRadialSpan313 (x ∘ Sum.inl)
      rwa [G.symm_apply_apply]
  · apply LinearMap.ext
    intro v
    change M (G.symm (G v))=M v
    rw [G.symm_apply_apply]

#print axioms transported_pinned_quotient608
end
end RectangularH3.FortyEight.SmallWide
