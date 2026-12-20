import SharedSpinePolynomialNormalFixed
import SharedSpineCommonRadical

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap Polynomial

/-- Evaluate an actual moving support member T(t)c(t) on the moving
pair tangent at the same marked point. -/
noncomputable def original_support_member_test {a b c : ℕ}
    (N : RawIndex a b c → ℂ[X]) (u : Fin c → ℂ[X])
    (x : Fin a → ℂ) (y : Fin b → ℂ) (η ρ : Vel a b) : ℂ[X] :=
  ∑ I : RawIndex a b c,
    N I * ((Polynomial.C (ρ.1 I.1) * pencilValue (y I.2.1) (η.2 I.2.1) +
      pencilValue (x I.1) (η.1 I.1) * Polynomial.C (ρ.2 I.2.1)) * u I.2.2)

theorem original_support_member_test_coeff_one {a b c : ℕ}
    (N : RawIndex a b c → ℂ[X]) (u : Fin c → ℂ[X])
    (x : Fin a → ℂ) (y : Fin b → ℂ) (η ρ : Vel a b) :
    let N₀ := rawNormal (fun I => (N I).coeff 0)
    let N₁ := rawNormal (fun I => (N I).coeff 1)
    let u₀ := fun k => (u k).coeff 0
    let u₁ := fun k => (u k).coeff 1
    (original_support_member_test N u x y η ρ).coeff 1 =
      (N₀ u₀) (pairD η.1 ρ.1 η.2 ρ.2) +
      (N₁ u₀ + N₀ u₁) (pairD x ρ.1 y ρ.2) := by
  dsimp only
  rw [show (rawNormal (fun I => (N I).coeff 1) (fun k => (u k).coeff 0) +
      rawNormal (fun I => (N I).coeff 0) (fun k => (u k).coeff 1))
        (pairD x ρ.1 y ρ.2) = _ from LinearMap.add_apply _ _ _]
  simp only [original_support_member_test,Polynomial.finsetSum_coeff,rawNormal_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i,j,k⟩ _
  have hC1 (v : ℂ) : (Polynomial.C v).coeff 1 = 0 := by simp
  simp only [coeff_one_mul_complex,coeff_zero_mul_complex,Polynomial.coeff_add,
    Polynomial.coeff_C_zero,hC1,pencilValue,Polynomial.coeff_X_zero,
    Polynomial.coeff_X_one, pairD]
  ring

/-- This is the moving singularity derivative needed for both the
stationary-T common radical and the U∘T motion, with the actual first jet
of the same polynomial third coefficient vector. -/
theorem original_support_member_singularity_jet {a b c : ℕ}
    (N : RawIndex a b c → ℂ[X]) (u : Fin c → ℂ[X])
    (x : Fin a → ℂ) (y : Fin b → ℂ) (η ρ : Vel a b)
    (h0 : original_support_member_test N u x y η ρ = 0) :
    let N₀ := rawNormal (fun I => (N I).coeff 0)
    let N₁ := rawNormal (fun I => (N I).coeff 1)
    let u₀ := fun k => (u k).coeff 0
    let u₁ := fun k => (u k).coeff 1
    (formJet (N₀ u₀) (N₁ u₀ + N₀ u₁) (pairDerivativeJet x y η ρ)).snd = 0 := by
  dsimp only
  rw [formJet_pairDerivative_snd, ← original_support_member_test_coeff_one, h0,Polynomial.coeff_zero]

#print axioms original_support_member_singularity_jet
end RectangularH3.SharedSpine.Literal
