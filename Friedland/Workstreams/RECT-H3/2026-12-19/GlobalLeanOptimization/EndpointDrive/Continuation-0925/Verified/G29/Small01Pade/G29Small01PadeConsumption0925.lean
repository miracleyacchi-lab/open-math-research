import G29Small01Lane0925

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open Polynomial
noncomputable section

private abbrev B : ℕ := 2^40
private abbrev φ := Nat.castRingHom (ZMod 1009)
private abbrev P₀ := NatTape packedP 1041
private abbrev Q₀ := NatTape packedQ 1042
private abbrev U₀ := NatTape packedU 1040
private abbrev V₀ := NatTape packedV 1041
private abbrev S₀ := NatTape packedmoments 2082

private theorem tape_eval (w m : ℕ) (h : w < B^m) : (NatTape w m).eval B = w :=
  eval_digit_trace (by decide) h

private theorem tape_degree (w m : ℕ) : (NatTape w m).natDegree ≤ m-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i h
  rw [natTape_coeff,if_neg (by omega)]

private theorem p_bound (i : ℕ) : P₀.coeff i ≤ 1023 :=
  decoded_prefix_bound_0925 (w := packedP) (m := 1041) (by decide) (by decide +kernel) le_rfl

private theorem q_bound (i : ℕ) : Q₀.coeff i ≤ 1023 :=
  decoded_prefix_bound_0925 (w := packedQ) (m := 1042) (by decide) (by decide +kernel) le_rfl

private theorem s_bound (i : ℕ) : S₀.coeff i ≤ 1023 :=
  decoded_prefix_bound_0925 (w := packedmoments) (m := 2082) (by decide) (by decide +kernel) le_rfl

private theorem u_bound (i : ℕ) : U₀.coeff i ≤ 1023 :=
  decoded_prefix_bound_0925 (w := packedU) (m := 1040) (by decide) (by decide +kernel) le_rfl

private theorem v_bound (i : ℕ) : V₀.coeff i ≤ 1023 :=
  decoded_prefix_bound_0925 (w := packedV) (m := 1041) (by decide) (by decide +kernel) le_rfl

theorem left_pade_modular_0925 :
    X^2082 ∣ (FieldTape packedQ 1042 *
        FieldTape packedmoments 2082 - FieldTape packedP 1041) := by
  let C := NatTape padeCarry 2082
  have ha (i : ℕ) (hi : i<2082) : (Q₀*S₀).coeff i < B := by
    have h := poly_coeff_prod_bound_0925 Q₀ S₀ i q_bound s_bound
    have hB : 1099511627776 = B := by decide
    rw [←hB]
    omega
  have hc (i : ℕ) (hi : i<2082) : P₀.coeff i+1009*C.coeff i < B := by
    have h₁ := p_bound i
    have h₂ : C.coeff i ≤ 2^20-1 :=
      decoded_prefix_bound_0925 (w := padeCarry) (m := 2082) (by decide) (by decide +kernel) le_rfl
    have hB : 1099511627776 = B := by decide
    rw [←hB]
    omega
  have he : (Q₀*S₀).eval B % B^2082 =
      (P₀.eval B + 1009*C.eval B) % B^2082 := by
    simp only [eval_mul,tape_eval _ _ (by decide +kernel :
      packedQ < B^1042),tape_eval _ _ (by decide +kernel : packedmoments < B^2082),
      tape_eval _ _ (by decide +kernel : packedP < B^1041), C,
      tape_eval _ _ (by decide +kernel : padeCarry < B^2082),← pow_mul]
    rw [left_pade_product]
    exact (Nat.mod_eq_of_lt (by decide +kernel)).symm
  rw [X_pow_dvd_iff]
  intro i hi
  have h := prefix_coeff_mod_of_packed_eval (p:=1009) (by decide : 0<B)
    (Q₀*S₀) P₀ C ha hc he i hi
  rw [Polynomial.map_mul] at h
  rw [coeff_sub,sub_eq_zero]
  exact h

theorem left_bezout_modular_0925 :
    FieldTape packedU 1040 * FieldTape packedQ 1042 +
      FieldTape packedV 1041 * FieldTape packedP 1041 = 1 := by
  let A := U₀*Q₀+V₀*P₀
  let C := NatTape bezoutCarry 2081
  have ha (i : ℕ) (hi : i<2082) : A.coeff i < B := by
    rw [show A=U₀*Q₀+V₀*P₀ from rfl,coeff_add]
    have h₁ := poly_coeff_prod_bound_0925 U₀ Q₀ i u_bound q_bound
    have h₂ := poly_coeff_prod_bound_0925 V₀ P₀ i v_bound p_bound
    have hB : 1099511627776 = B := by decide
    rw [←hB]
    omega
  have hc (i : ℕ) (hi : i<2082) : (1 : ℕ[X]).coeff i+1009*C.coeff i < B := by
    have h₁ : (1 : ℕ[X]).coeff i ≤ 1 := by rw [coeff_one]; split <;> decide
    have h₂ : C.coeff i ≤ 2^20-1 :=
      decoded_prefix_bound_0925 (w := bezoutCarry) (m := 2081) (by decide) (by decide +kernel) le_rfl
    have hB : 1099511627776 = B := by decide
    rw [←hB]
    omega
  have he : A.eval B % B^2082 = ((1 : ℕ[X]).eval B + 1009*C.eval B) % B^2082 := by
    simp only [A,eval_add,eval_mul,eval_one,
      tape_eval _ _ (by decide +kernel : packedU < B^1040),
      tape_eval _ _ (by decide +kernel : packedQ < B^1042),
      tape_eval _ _ (by decide +kernel : packedV < B^1041),
      tape_eval _ _ (by decide +kernel : packedP < B^1041),
      C,tape_eval _ _ (by decide +kernel : bezoutCarry < B^2081)]
    rw [left_bezout_product]
  have hA : A.natDegree ≤ 2080 := by
    have hu : U₀.natDegree ≤ 1039 := tape_degree packedU 1040
    have hq : Q₀.natDegree ≤ 1041 := tape_degree packedQ 1042
    have hv : V₀.natDegree ≤ 1040 := tape_degree packedV 1041
    have hp : P₀.natDegree ≤ 1040 := tape_degree packedP 1041
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have h := natDegree_mul_le (p := U₀) (q := Q₀)
      omega
    · have h := natDegree_mul_le (p := V₀) (q := P₀)
      omega
  have hh : A.map φ = 1 := by
    ext i
    by_cases hi : i<2082
    · simpa only [Polynomial.map_one] using
        prefix_coeff_mod_of_packed_eval (p:=1009) (by decide : 0<B)
          A 1 C ha hc he i hi
    · rw [coeff_map,coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i),map_zero,
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_one]; omega : (1 : (ZMod 1009)[X]).natDegree < i)]
  simpa only [A,Polynomial.map_add,Polynomial.map_mul,FieldTape] using hh

#print axioms left_pade_modular_0925
#print axioms left_bezout_modular_0925
end
end RectangularH3.Krylov.Small01LeftPolyTapes
