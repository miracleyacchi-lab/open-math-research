import SharedSpineActualNormalRows
import SharedSpineLiteralPivotKernel
import SharedSpineFixedPivotMinors
import Mathlib.Tactic.Ring

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap Matrix Polynomial
open scoped BigOperators

theorem one_marked_base_readback {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ) (s : Fin r)
    (η : Vel a b) (ζ : Fin c → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
    (oneMarkedLiftPolynomial (otherRawLift x y z ρ w s)
      (x s) (y s) (z s) (w s) (ρ s) η ζ (i,j,k)).coeff 0 =
      sumD x (fun t => (ρ t).1) y (fun t => (ρ t).2) z w i j k := by
  simp only [oneMarkedLiftPolynomial, pencilValue, coeff_add, coeff_zero_mul_complex,
    coeff_C_zero, coeff_X_zero, mul_zero, add_zero]
  unfold sumD otherRawLift pairD radial
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
  ring

/-- The original same-mark contact supplier with an actual polynomial
normal produced for every variation by one choice of base pivot labels.

The remaining original geometric facts here are specific: the actual physical normal rows have the pivot rank bound on an infinite
set along each line (hence all indicated bordered minors vanish); the
normal rank bound holds on these very moved normal kernels; the pure
full lift is the one with the indicated unprojected radial correction. -/
theorem contact_of_original_fixed_pivot_family
    {a b c r : ℕ} {p n q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ) (s : Fin r)
    (U : Submodule ℂ (Vel a b)) (hρ : ρ s ∈ U)
    (N0 : RawIndex a b c → ℂ)
    (er : p ⊕ n ≃ RawArm a b c r) (ec : p ⊕ q ≃ RawIndex a b c)
    (e : Fin c → ℂ) (v : Pair a b)
    (he : e ∈ LinearMap.ker (rawNormal N0))
    (hv : ∀ F ∈ LinearMap.range (rawNormal N0), F v = 0)
    (hPure : ∀ i j k, sumD x (fun t => (ρ t).1) y (fun t => (ρ t).2) z w i j k = v i j * e k)
    (hFamily : ∀ (η : U) (ζ : Fin c → ℂ),
      let A := actualNormalRows (oneLabelPencil x s η.val.1)
        (oneLabelPencil y s η.val.2) (oneLabelPencil z s ζ)
      ∃ (B : Matrix p p ℂ[X]) (C : Matrix p q ℂ[X])
        (D : Matrix n p ℂ[X]) (E : Matrix n q ℂ[X]) (S : Set ℂ),
        A.submatrix er ec = Matrix.fromBlocks B C D E ∧
        S.Infinite ∧
        (∀ t ∈ S, (A.map (Polynomial.evalRingHom t)).rank ≤ Fintype.card p) ∧
        (B.map (Polynomial.evalRingHom 0)).det ≠ 0 ∧
        A.map (Polynomial.evalRingHom 0) *ᵥ N0 = 0 ∧
        (∀ N, A *ᵥ N = 0 → ∀ t : ℂ,
          finrank ℂ (LinearMap.range (rawNormal (fun i => (N i).eval t))) ≤
            finrank ℂ (LinearMap.range (rawNormal N0)))) :
    let r₀ : U := ⟨ρ s,hρ⟩
    (U.subtype.dualMap.comp (rawThirdEval (x s) (y s) (rawNormal N0))).flip r₀ = 0 ∧
      ∀ η : U, (U.subtype.dualMap.comp (rawThirdEval (x s) (y s) (rawNormal N0))).flip η = 0 →
        (rawNormal N0 (z s)) (pairD (ρ s).1 η.val.1 (ρ s).2 η.val.2) = 0 := by
  let r₀ : U := ⟨ρ s,hρ⟩
  apply fixed_lift_contact_of_same_polynomial_sections (otherRawLift x y z ρ w s) N0
    (x s) (y s) (z s) (w s) U r₀ e v he hv
  · intro η ζ
    let A := actualNormalRows (oneLabelPencil x s η.val.1)
      (oneLabelPencil y s η.val.2) (oneLabelPencil z s ζ)
    obtain ⟨B,C,D,E,S,hB1,hS,hRank,hB0,hN0,hR⟩ := hFamily η ζ
    have hminor := bordered_minors_zero_of_infinite_rank_bound A er ec B C D E hB1 S hS hRank
    obtain ⟨N,hN,hEval⟩ :=
      fixed_pivot_section_original_indices A er ec B C D E hB1 hminor hB0 N0 hN0
    exact ⟨N,hEval,hR N hN,normalPairing_of_one_label_actual_rows x y z ρ w s η.val ζ N hN⟩
  · rintro η ζ ⟨i,j,k⟩
    rw [one_marked_base_readback]
    exact hPure i j k

#print axioms contact_of_original_fixed_pivot_family
end RectangularH3.SharedSpine.Literal
