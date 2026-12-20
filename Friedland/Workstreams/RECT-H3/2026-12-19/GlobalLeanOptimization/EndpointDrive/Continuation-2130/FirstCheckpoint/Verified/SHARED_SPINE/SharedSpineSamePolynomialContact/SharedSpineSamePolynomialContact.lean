import SharedSpinePolynomialNormalFixed

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap Polynomial
open scoped BigOperators

theorem pairedLiftDifferential_raw_eq {a b c : ℕ}
    (A : RawIndex a b c → ℂ)
    (x : Fin a → ℂ) (y : Fin b → ℂ) (z w : Fin c → ℂ)
    (ρ η : Vel a b) (ζ : Fin c → ℂ) :
    pairedLiftDifferential x y (rawNormal A) z w ρ η ζ =
      ∑ i : RawIndex a b c, A i *
      (pairD x ρ.1 y ρ.2 i.1 i.2.1 * ζ i.2.2 +
        pairD ρ.1 η.1 ρ.2 η.2 i.1 i.2.1 * z i.2.2 +
        pairD x η.1 y η.2 i.1 i.2.1 * w i.2.2) := by
  unfold pairedLiftDifferential
  simp only [rawNormal_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The original fixed pure lift is in contact whenever it can be tested
against matched polynomial normal sections for each marked perturbation:
the first coefficient/rank tangent and hkill are now conclusions. -/
theorem fixed_lift_contact_of_same_polynomial_sections {a b c : ℕ}
    (other : RawIndex a b c → ℂ) (A : RawIndex a b c → ℂ)
    (x : Fin a → ℂ) (y : Fin b → ℂ) (z w : Fin c → ℂ)
    (U : Submodule ℂ (Vel a b)) (ρ : U)
    (e : Fin c → ℂ) (v : Pair a b)
    (he : e ∈ LinearMap.ker (rawNormal A))
    (hv : ∀ F ∈ LinearMap.range (rawNormal A), F v = 0)
    (hsection : ∀ (η : U) (ζ : Fin c → ℂ), ∃ N : RawIndex a b c → ℂ[X],
      (∀ i, (N i).eval 0 = A i) ∧
      (∀ t : ℂ, finrank ℂ (LinearMap.range (rawNormal (fun i => (N i).eval t))) ≤
        finrank ℂ (LinearMap.range (rawNormal A))) ∧
      normalPairing N (oneMarkedLiftPolynomial other x y z w ρ.val η.val ζ) = 0)
    (hbase : ∀ (η : U) (ζ : Fin c → ℂ) i,
      (oneMarkedLiftPolynomial other x y z w ρ.val η.val ζ i).coeff 0 =
        v i.1 i.2.1 * e i.2.2) :
    (U.subtype.dualMap.comp (rawThirdEval x y (rawNormal A))).flip ρ = 0 ∧
      ∀ η : U, (U.subtype.dualMap.comp (rawThirdEval x y (rawNormal A))).flip η = 0 →
        (rawNormal A z) (pairD ρ.val.1 η.val.1 ρ.val.2 η.val.2) = 0 := by
  apply lift_velocity_mem_contact_of_differential_zero x y (rawNormal A) U z w ρ
  intro η ζ
  obtain ⟨N,hN,hR,hpair⟩ := hsection η ζ
  have hb0 : (fun i => (N i).eval 0) = A := funext hN
  have hb1 : (fun i => (N i).coeff 0) = A :=
    funext (fun i => (Polynomial.coeff_zero_eq_eval_zero _).trans (hN i))
  have hfixed := rank_bounded_literal_normal_hfixed N
    (oneMarkedLiftPolynomial other x y z w ρ.val η.val ζ) e v
    (by rw [hb0]; exact hR) (by rw [hb0]; exact he) (by rw [hb0]; exact hv) (hbase η ζ)
  have hk := oneMarked_original_normal_kill other x y z w ρ.val η.val ζ N hpair hfixed
  rw [pairedLiftDifferential_raw_eq]
  rw [← hb1]
  exact hk

#print axioms fixed_lift_contact_of_same_polynomial_sections
end RectangularH3.SharedSpine.Literal
