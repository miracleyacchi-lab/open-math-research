import SharedSpineActualNormalPencilLinearized
import SharedSpineFixedPivotPrescribedJet
import SharedSpineFixedPivotMinors

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap Polynomial

/-- The exact all-label original normal incidence realizes the
prescribed first jet once the two physical linearized equations hold.
There is no independently stipulated analytic arc. -/
theorem actual_all_mark_normal_prescribed_jet
    {a b c r : ℕ} {p n q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ)
    (N₀ N₁ : RawIndex a b c → ℂ)
    (er : p ⊕ n ≃ RawArm a b c r) (ec : p ⊕ q ≃ RawIndex a b c)
    (hPivot : ((originalNormalMatrix x y z).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0)
    (hN₀ : originalNormalMatrix x y z *ᵥ N₀ = 0)
    (hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ Fintype.card p)
    (hR : ∀ (s : Fin r) (u : Fin c → ℂ), rawNormal N₁ u (radial (x s) (y s)) +
      rawNormal N₀ u (pairD (x s) (ρ s).1 (y s) (ρ s).2) = 0)
    (hP : ∀ (s : Fin r) (τ : Vel a b),
      (rawNormal N₁ (z s) + rawNormal N₀ (w s)) (pairD (x s) τ.1 (y s) τ.2) +
      rawNormal N₀ (z s) (pairD (ρ s).1 τ.1 (ρ s).2 τ.2) = 0) :
    ∃ N : RawIndex a b c → ℂ[X], actual_all_mark_normal_pencil x y z ρ w *ᵥ N = 0 ∧
      (∀ i, (N i).eval 0 = N₀ i) ∧ ∀ i, (N i).coeff 1 = N₁ i := by
  let A := actual_all_mark_normal_pencil x y z ρ w
  let B := A.submatrix (fun i => er (.inl i)) (fun j => ec (.inl j))
  let C := A.submatrix (fun i => er (.inl i)) (fun j => ec (.inr j))
  let D := A.submatrix (fun i => er (.inr i)) (fun j => ec (.inl j))
  let E := A.submatrix (fun i => er (.inr i)) (fun j => ec (.inr j))
  have hb : A.submatrix er ec = Matrix.fromBlocks B C D E := by
    ext (i | i) (j | j) <;> rfl
  have hA0 : A.map (Polynomial.evalRingHom 0) = originalNormalMatrix x y z := by
    unfold A actual_all_mark_normal_pencil
    rw [originalNormal_eval]
    simp [pencilValue]
  have hB : (B.map (Polynomial.evalRingHom 0)).det ≠ 0 := by
    change (((A.map (Polynomial.evalRingHom 0)).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det) ≠ 0
    rw [hA0]
    exact hPivot
  have hr (t : ℂ) (_ : t ∈ Set.univ) :
      (A.map (Polynomial.evalRingHom t)).rank ≤ Fintype.card p := by
    unfold A actual_all_mark_normal_pencil
    rw [originalNormal_eval]
    exact hMax _ _ _
  have hUniv : (Set.univ : Set ℂ).Infinite :=
    @Set.infinite_univ ℂ (Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective)
  have hm := bordered_minors_zero_of_infinite_rank_bound A er ec B C D E hb
    Set.univ hUniv hr
  exact fixed_pivot_section_original_jet A er ec B C D E hb hm hB N₀ N₁
    (by rwa [hA0]) (actual_all_mark_normal_pencil_linearized x y z ρ w N₀ N₁ hR hP)

#print axioms actual_all_mark_normal_prescribed_jet
end RectangularH3.SharedSpine.Literal
