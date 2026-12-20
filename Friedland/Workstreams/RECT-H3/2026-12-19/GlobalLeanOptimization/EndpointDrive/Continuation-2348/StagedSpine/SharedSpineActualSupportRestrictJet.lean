import SharedSpineOriginalSupportMemberJet
import SharedSpineLiteralPivotKernel
import SharedSpineFixedPivotMinors

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap Polynomial

/-- The actual moving support-to-pair restriction, in one constant
coordinate chart of pair velocities. -/
noncomputable def original_support_restrict_rows {I : Type*} {a b c : ℕ}
    (N : RawIndex a b c → ℂ[X]) (x : Fin a → ℂ) (y : Fin b → ℂ)
    (η : Vel a b) (ρ : I → Vel a b) :
    Matrix I (Fin c) ℂ[X] := fun i k =>
  ∑ p : Fin a, ∑ q : Fin b, N (p,q,k) *
      (Polynomial.C ((ρ i).1 p) * pencilValue (y q) (η.2 q) +
        pencilValue (x p) (η.1 p) * Polynomial.C ((ρ i).2 q))

theorem original_support_restrict_rows_apply {I : Type*} {a b c : ℕ}
    (N : RawIndex a b c → ℂ[X]) (u : Fin c → ℂ[X])
    (x : Fin a → ℂ) (y : Fin b → ℂ) (η : Vel a b) (ρ : I → Vel a b) (i : I) :
    (original_support_restrict_rows N x y η ρ *ᵥ u) i =
      original_support_member_test N u x y η (ρ i) := by
  change (∑ k : Fin c, (∑ p : Fin a, ∑ q : Fin b, N (p,q,k) *
      (Polynomial.C ((ρ i).1 p) * pencilValue (y q) (η.2 q) +
        pencilValue (x p) (η.1 p) * Polynomial.C ((ρ i).2 q))) * u k) = _
  rw [original_support_member_test,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc]

/-- From the actual constant-rank condition on the moving support row
matrix, extend a given singular form's original third preimage.
This reads back the genuine same-point first derivative used in PROOF. -/
theorem actual_support_member_jet_from_restrict_pivot {I : Type*} {a b c : ℕ}
    {p n q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (N : RawIndex a b c → ℂ[X]) (x : Fin a → ℂ) (y : Fin b → ℂ)
    (η : Vel a b) (ρ : I → Vel a b)
    (er : p ⊕ n ≃ I) (ec : p ⊕ q ≃ Fin c)
    (B : Matrix p p ℂ[X]) (C : Matrix p q ℂ[X])
    (D : Matrix n p ℂ[X]) (E : Matrix n q ℂ[X])
    (S : Set ℂ) (hS : S.Infinite)
    (hblock : (original_support_restrict_rows N x y η ρ).submatrix er ec =
      Matrix.fromBlocks B C D E)
    (hrank : ∀ t ∈ S, ((original_support_restrict_rows N x y η ρ).map
      (Polynomial.evalRingHom t)).rank ≤ Fintype.card p)
    (hpivot : (B.map (Polynomial.evalRingHom 0)).det ≠ 0)
    (u₀ : Fin c → ℂ)
    (hu₀ : (original_support_restrict_rows N x y η ρ).map
      (Polynomial.evalRingHom 0) *ᵥ u₀ = 0) :
    let N₀ := rawNormal (fun I => (N I).coeff 0)
    let N₁ := rawNormal (fun I => (N I).coeff 1)
    ∃ u₁ : Fin c → ℂ, ∀ i : I,
      (formJet (N₀ u₀) (N₁ u₀ + N₀ u₁) (pairDerivativeJet x y η (ρ i))).snd = 0 := by
  let A := original_support_restrict_rows N x y η ρ
  have hminor := bordered_minors_zero_of_infinite_rank_bound A er ec B C D E hblock S hS hrank
  obtain ⟨u,hu,hu0⟩ := fixed_pivot_section_original_indices A er ec B C D E hblock hminor hpivot u₀ hu₀
  have hzero : (fun k => (u k).coeff 0) = u₀ :=
    funext fun k => (Polynomial.coeff_zero_eq_eval_zero _).trans (hu0 k)
  refine ⟨fun k => (u k).coeff 1,?_⟩
  intro i
  have hrow := congrFun hu i
  change (original_support_restrict_rows N x y η ρ *ᵥ u) i = 0 at hrow
  rw [original_support_restrict_rows_apply] at hrow
  have hderiv := original_support_member_singularity_jet N u x y η (ρ i) hrow
  dsimp only at hderiv
  rw [hzero] at hderiv
  exact hderiv

#print axioms actual_support_member_jet_from_restrict_pivot
end RectangularH3.SharedSpine.Literal
