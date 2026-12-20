import SharedSpineActualSupportSingular
import SharedSpineActualLocalContactMovement

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap Matrix Polynomial

/-- Extend the actual G in the actual P_i along one physical polynomial
normal. The row-rank bound/pivot is for the literal restriction in a
fixed velocity basis of that very local chart. -/
theorem original_support_jet_all_velocity_tests
    {I : Type*} {a b c : ℕ} {p n q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (N : RawIndex a b c → ℂ[X]) (x : Fin a → ℂ) (y : Fin b → ℂ)
    (η : Vel a b) (U : Submodule ℂ (Vel a b)) (basisU : Basis I ℂ U)
    (er : p ⊕ n ≃ I) (ec : p ⊕ q ≃ Fin c)
    (B : Matrix p p ℂ[X]) (C : Matrix p q ℂ[X])
    (D : Matrix n p ℂ[X]) (E : Matrix n q ℂ[X])
    (S : Set ℂ) (hS : S.Infinite)
    (hblock : (original_support_restrict_rows N x y η (fun i => (basisU i).val)).submatrix er ec =
      Matrix.fromBlocks B C D E)
    (hrank : ∀ t ∈ S, ((original_support_restrict_rows N x y η (fun i => (basisU i).val)).map
      (Polynomial.evalRingHom t)).rank ≤ Fintype.card p)
    (hpivot : (B.map (Polynomial.evalRingHom 0)).det ≠ 0)
    (u₀ : Fin c → ℂ)
    (hG : rawNormal (fun I => (N I).coeff 0) u₀ ∈
      actual_raw_singular_support (rawNormal (fun I => (N I).coeff 0)) x y U) :
    let N₀ := rawNormal (fun I => (N I).coeff 0)
    let N₁ := rawNormal (fun I => (N I).coeff 1)
    ∃ u₁ : Fin c → ℂ, ∀ ρ : U,
      (formJet (N₀ u₀) (N₁ u₀ + N₀ u₁) (pairDerivativeJet x y η ρ.val)).snd = 0 := by
  obtain ⟨u₁,hu₁⟩ := actual_support_member_jet_from_restrict_pivot N x y η
    (fun i => (basisU i).val) er ec B C D E S hS hblock hrank hpivot u₀
      (actual_initial_support_restrict_kernel N x y η U basisU u₀ hG)
  let N₀ := rawNormal (fun I => (N I).coeff 0)
  let N₁ := rawNormal (fun I => (N I).coeff 1)
  let L : Dual ℂ U := ((hessianForm (N₀ u₀) η) +
    ((N₁ u₀ + N₀ u₁).comp (pairDLinear x y))).comp U.subtype
  have hL : L = 0 := by
    apply basisU.ext
    intro i
    change (N₀ u₀) (pairD η.1 (basisU i).val.1 η.2 (basisU i).val.2) +
      (N₁ u₀ + N₀ u₁) (pairD x (basisU i).val.1 y (basisU i).val.2) = 0
    simpa only [formJet_pairDerivative_snd] using hu₁ i
  refine ⟨u₁,?_⟩
  intro ρ
  rw [formJet_pairDerivative_snd]
  have hz := DFunLike.congr_fun hL ρ
  exact hz

#print axioms original_support_jet_all_velocity_tests
end RectangularH3.SharedSpine.Literal
