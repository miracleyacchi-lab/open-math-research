/-
  Stage 16 (Gemini): Pure Lean 4.33.1 proof core for V24 Corollary 7.5,
  Theorem 7.6 (analytic half d ≥ 32 and k ≤ 3 / (29) → (28) → (26)),
  and complete arithmetic closure of the F2 residual box
  (501 ≤ b, 2 * b < 3 * a, a ≤ b) to V24 Theorem 7.4's integer test (26).

  Zero external dependencies (pure Lean 4.33.1 Init).
  Strict verification flags:
    lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000
-/
namespace RectangularH3.GeminiU2.F2Core

/-- Standard ceiling division on `Nat`, matching Mathlib's `Nat.ceilDiv`. -/
def ceilDiv (x y : Nat) : Nat := (x + y - 1) / y

/-- V24 §7.11: `H = d + min (a - 3) (b - d - 1) = min (d + (a - 3)) (b - 1)`. -/
def H74 (a b d : Nat) : Nat := min (d + (a - 3)) (b - 1)

/-- V24 §7.11: `k = ⌈E / H⌉`. -/
def K74 (a b E d : Nat) : Nat := ceilDiv E (H74 a b d)

/-- Exact counterpart of `RectangularH3.Reduction980.bounds986` (parameterized by `d, L`). -/
def Bounds986 (a b d L : Nat) : Prop :=
  ∀ j : Nat, 5 ≤ j → j + 8 ≤ a → 3 * j * j + 5 * j ≤ 2 * b → (j - 2) * d < L

/-- V24 Theorem 7.4 inequality (26) cleared of the positive denominator `k`:
    `k * max(0, 1 + h*p - r*g) + b * g * max(0, z - k*(d - g)) > k * p * z`
    for all integers `1 ≤ p ≤ min c (E - 1)`, `max 1 (p - L) ≤ g ≤ min d p`,
    with `z = E - p` and `h = r - c`. -/
def Thm74Inequality (b c E r d L k : Nat) : Prop :=
  ∀ p g : Nat,
    1 ≤ p → p ≤ min c (E - 1) →
    1 ≤ g → p ≤ g + L → g ≤ min d p →
    let z : Int := (E : Int) - (p : Int)
    let h : Int := (r : Int) - (c : Int)
    let term1 : Int := max 0 (1 + h * (p : Int) - (r : Int) * (g : Int))
    let term2 : Int := max 0 (z - (k : Int) * ((d : Int) - (g : Int)))
    (k : Int) * term1 + (b : Int) * (g : Int) * term2 > (k : Int) * (p : Int) * z

/-- V24 Corollary 7.5 hypothesis (28) cleared of denominators (`A = (E - k*d) / (k*E)`):
    `A > 0`, `b * d * A ≥ E`, `r ≥ E / A`, `r ≥ E^2 / d`. -/
def Cond28 (b E r d k : Nat) : Prop :=
  0 < k ∧ k * d < E ∧
  k * E * E ≤ b * d * (E - k * d) ∧
  k * E * E ≤ r * (E - k * d) ∧
  E * E ≤ r * d

/-- V24 Theorem 7.6 sufficient condition (29):
    `b * d * (L - 2*d) ≥ 3 * E^2`, `r * (L - 2*d) ≥ 3 * E^2`, `r * d ≥ E^2`. -/
def Cond29 (b E r d L : Nat) : Prop :=
  2 * d < L ∧
  3 * E * E ≤ b * d * (L - 2 * d) ∧
  3 * E * E ≤ r * (L - 2 * d) ∧
  E * E ≤ r * d

/-! ### Basic arithmetic helpers -/

theorem ceilDiv_le_iff_le_mul {x y m : Nat} (hy : 0 < y) (hx : x ≤ m * y) :
    ceilDiv x y ≤ m := by
  unfold ceilDiv
  have h1 : x + y - 1 < (m + 1) * y := by
    have : (m + 1) * y = m * y + y := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : (x + y - 1) / y < m + 1 := (Nat.div_lt_iff_lt_mul hy).mpr h1
  omega

theorem ceilDiv_pos {x y : Nat} (hx : 0 < x) (hy : 0 < y) : 1 ≤ ceilDiv x y := by
  unfold ceilDiv
  exact (Nat.le_div_iff_mul_le hy).mpr (by omega)

theorem cost_to_he_ge_rd {c E r d L : Nat}
    (heq : E = L + d) (hd : 0 < d) (hcost : c * E ≤ r * L) :
    c ≤ r ∧ r * d ≤ (r - c) * E := by
  have hEpos : 0 < E := by omega
  have hcr : c ≤ r := by
    have h1 : c * E ≤ r * E := Nat.le_trans hcost (Nat.mul_le_mul_left r (by omega))
    exact Nat.le_of_mul_le_mul_right h1 hEpos
  have h2 : r * d + c * E ≤ r * E := by
    calc r * d + c * E ≤ r * d + r * L := Nat.add_le_add_left hcost (r * d)
      _ = r * (d + L) := (Nat.mul_add r d L).symm
      _ = r * E := by rw [Nat.add_comm d L, ← heq]
  have h3 : (r - c) * E = r * E - c * E := Nat.sub_mul r c E
  refine ⟨hcr, ?_⟩
  omega

theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ c * (b - a) := Int.mul_nonneg hc h1
  have h3 : c * (b - a) = c * b - c * a := Int.mul_sub c b a
  omega

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left h hc

theorem int_mul_lt_mul_of_pos_left {a b c : Int} (h : a < b) (hc : 0 < c) :
    c * a < c * b := by
  have h1 : 0 < b - a := by omega
  have h2 : 0 < c * (b - a) := Int.mul_pos hc h1
  have h3 : c * (b - a) = c * b - c * a := Int.mul_sub c b a
  omega

theorem int_mul_lt_mul_of_pos_right {a b c : Int} (h : a < b) (hc : 0 < c) :
    a * c < b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact int_mul_lt_mul_of_pos_left h hc

theorem int_lt_of_mul_lt_mul_left {a b c : Int} (h : c * a < c * b) (hc : 0 < c) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := by omega
    have := int_mul_le_mul_of_nonneg_left hge (by omega : (0 : Int) ≤ c)
    omega

theorem int_le_of_mul_le_mul_left {a b c : Int} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := by omega
    have := int_mul_lt_mul_of_pos_left hgt hc
    omega

/-! ### V24 Corollary 7.5: `(28) → (26)` (complete integer proof) -/

/-- Full proof of V24 Corollary 7.5 (p. 216–217):
    From `(28)` (`Cond28 b E r d k`) and `c * E ≤ r * L` (`E = L + d`, `d > 0`),
    Theorem 7.4's integer inequality `(26)` holds for all valid `(p, g)`. -/
theorem cor75_of_cond28 {b c E r d L k : Nat}
    (heq : E = L + d) (hd : 0 < d) (hcost : c * E ≤ r * L)
    (h28 : Cond28 b E r d k) :
    Thm74Inequality b c E r d L k := by
  obtain ⟨hkpos, hkd, hbdA, hrA, hrd⟩ := h28
  obtain ⟨hcr, hhe_nat⟩ := cost_to_he_ge_rd heq hd hcost
  intro p g hp1 hp_hi hg1 _ hg_hi
  have hpE : p < E := by omega
  -- Lift all quantities to Int
  let bI : Int := (b : Int)
  let E_I : Int := (E : Int)
  let rI : Int := (r : Int)
  let dI : Int := (d : Int)
  let kI : Int := (k : Int)
  let pI : Int := (p : Int)
  let gI : Int := (g : Int)
  let zI : Int := E_I - pI
  let hI : Int := rI - (c : Int)
  let A_I : Int := E_I - kI * dI
  let D_I : Int := pI * dI - gI * E_I
  have hEpos : 0 < E_I := by omega
  have hdpos : 0 < dI := by omega
  have hkposI : 0 < kI := by omega
  have hgpos : 0 < gI := by omega
  have hzpos : 0 < zI := by omega
  have hApos : 0 < A_I := by
    change 0 < (E : Int) - (k : Int) * (d : Int)
    have : ((k * d : Nat) : Int) < (E : Int) := Int.ofNat_lt.mpr hkd
    rw [Int.natCast_mul] at this
    omega
  have hpz : pI + zI = E_I := by omega
  -- Lifted (28) inequalities
  have hbdA_I : kI * E_I * E_I ≤ bI * dI * A_I := by
    have h1 : ((k * E * E : Nat) : Int) ≤ ((b * d * (E - k * d) : Nat) : Int) :=
      Int.ofNat_le.mpr hbdA
    have hsub : ((E - k * d : Nat) : Int) = A_I := by
      have hle : k * d ≤ E := Nat.le_of_lt hkd
      rw [Int.ofNat_sub hle, Int.natCast_mul]
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, hsub] at h1
    exact h1
  have hrA_I : kI * E_I * E_I ≤ rI * A_I := by
    have h1 : ((k * E * E : Nat) : Int) ≤ ((r * (E - k * d) : Nat) : Int) :=
      Int.ofNat_le.mpr hrA
    have hsub : ((E - k * d : Nat) : Int) = A_I := by
      have hle : k * d ≤ E := Nat.le_of_lt hkd
      rw [Int.ofNat_sub hle, Int.natCast_mul]
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, hsub] at h1
    exact h1
  have hrd_I : E_I * E_I ≤ rI * dI := by
    have h1 : ((E * E : Nat) : Int) ≤ ((r * d : Nat) : Int) := Int.ofNat_le.mpr hrd
    rw [Int.natCast_mul, Int.natCast_mul] at h1
    exact h1
  have hhe_I : rI * dI ≤ hI * E_I := by
    have h1 : ((r * d : Nat) : Int) ≤ (((r - c) * E : Nat) : Int) := Int.ofNat_le.mpr hhe_nat
    rw [Int.natCast_mul, Int.natCast_mul, Int.ofNat_sub hcr] at h1
    exact h1
  -- Key identities:
  -- (1) E_I * (hI * pI - rI * gI) ≥ rI * D_I
  have h_hp_rg : rI * D_I ≤ E_I * (hI * pI - rI * gI) := by
    have h1 : pI * (rI * dI) ≤ pI * (hI * E_I) :=
      int_mul_le_mul_of_nonneg_left hhe_I (by omega)
    have hEq1 : E_I * (hI * pI - rI * gI) = pI * (hI * E_I) - rI * (gI * E_I) := by
      rw [Int.mul_sub]
      have ha : E_I * (hI * pI) = pI * (hI * E_I) := by
        rw [Int.mul_comm hI pI, Int.mul_left_comm, Int.mul_comm E_I hI]
      have hb : E_I * (rI * gI) = rI * (gI * E_I) := by
        rw [Int.mul_left_comm, Int.mul_comm E_I gI]
      rw [ha, hb]
    have hEq2 : rI * D_I = pI * (rI * dI) - rI * (gI * E_I) := by
      dsimp only [D_I]
      rw [Int.mul_sub, Int.mul_left_comm]
    rw [hEq1, hEq2]
    omega
  -- (2) E_I * (zI - kI * (dI - gI)) = zI * A_I - kI * D_I
  have h_z_id : E_I * (zI - kI * (dI - gI)) = zI * A_I - kI * D_I := by
    dsimp only [A_I, D_I]
    have h1 : E_I * (zI - kI * (dI - gI)) = E_I * zI - kI * dI * E_I + kI * gI * E_I := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have t1 : E_I * (kI * dI) = kI * dI * E_I := Int.mul_comm E_I (kI * dI)
      have t2 : E_I * (kI * gI) = kI * gI * E_I := Int.mul_comm E_I (kI * gI)
      omega
    have h2 : zI * (E_I - kI * dI) - kI * (pI * dI - gI * E_I) =
        E_I * zI - kI * dI * (zI + pI) + kI * gI * E_I := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
      have s1 : zI * E_I = E_I * zI := Int.mul_comm zI E_I
      have s2 : zI * (kI * dI) = kI * dI * zI := Int.mul_comm zI (kI * dI)
      have s3 : kI * (pI * dI) = kI * dI * pI := by
        rw [Int.mul_comm pI dI, ← Int.mul_assoc kI dI pI]
      have s4 : kI * (gI * E_I) = kI * gI * E_I := (Int.mul_assoc kI gI E_I).symm
      omega
    rw [h1, h2]
    have hzp : zI + pI = E_I := by omega
    rw [hzp]
  -- Goal shape
  show kI * max 0 (1 + hI * pI - rI * gI) + bI * gI * max 0 (zI - kI * (dI - gI)) > kI * pI * zI
  -- Split on sign of D_I = pI * dI - gI * E_I
  by_cases hDneg : D_I < 0
  ·
    -- Case 1: Δ < 0 (g * E > p * d). Second term alone exceeds k * p * z.
    have ht1 : 0 ≤ kI * max 0 (1 + hI * pI - rI * gI) :=
      Int.mul_nonneg (by omega) (Int.le_max_left 0 _)
    have hpos_rhs : zI * A_I < zI * A_I - kI * D_I := by
      have : kI * D_I < 0 := by
        have := int_mul_lt_mul_of_pos_left hDneg hkposI
        simpa using this
      omega
    have hzA_pos : 0 < zI * A_I := Int.mul_pos hzpos hApos
    have hterm2_pos : 0 < zI - kI * (dI - gI) := by
      apply int_lt_of_mul_lt_mul_left (c := E_I) _ hEpos
      rw [Int.mul_zero, h_z_id]
      omega
    have hmax2 : max 0 (zI - kI * (dI - gI)) = zI - kI * (dI - gI) :=
      Int.max_eq_right (by omega)
    rw [hmax2]
    have hbpos : 0 < bI := by
      by_cases h : 0 < bI
      · exact h
      · have hb_eq : bI = 0 := by omega
        rw [hb_eq, Int.zero_mul, Int.zero_mul] at hbdA_I
        have : 0 < kI * E_I * E_I := Int.mul_pos (Int.mul_pos hkposI hEpos) hEpos
        omega
    have hmul_lt : dI * E_I * (kI * pI * zI) < dI * E_I * (bI * gI * (zI - kI * (dI - gI))) := by
      have hL : dI * E_I * (bI * gI * (zI - kI * (dI - gI))) =
          bI * dI * gI * (zI * A_I - kI * D_I) := by
        rw [← h_z_id]
        have e1 : dI * E_I * (bI * gI * (zI - kI * (dI - gI))) =
            dI * (bI * gI) * (E_I * (zI - kI * (dI - gI))) := by
          rw [Int.mul_assoc, Int.mul_left_comm E_I (bI * gI), ← Int.mul_assoc, Int.mul_assoc]
        have e2 : dI * (bI * gI) = bI * dI * gI := by
          rw [← Int.mul_assoc, Int.mul_comm dI bI]
        rw [e1, e2]
      have hgt1 : bI * dI * gI * (zI * A_I) < bI * dI * gI * (zI * A_I - kI * D_I) :=
        int_mul_lt_mul_of_pos_left hpos_rhs (Int.mul_pos (Int.mul_pos hbpos hdpos) hgpos)
      have hge2 : gI * zI * (kI * E_I * E_I) ≤ gI * zI * (bI * dI * A_I) :=
        int_mul_le_mul_of_nonneg_left hbdA_I (Int.mul_nonneg (by omega) (by omega))
      have hEqA : gI * zI * (bI * dI * A_I) = bI * dI * gI * (zI * A_I) := by grind
      have hgt3 : dI * E_I * (kI * pI * zI) < gI * zI * (kI * E_I * E_I) := by
        have hpd_lt : pI * dI < gI * E_I := by omega
        have hfac : 0 < kI * E_I * zI := Int.mul_pos (Int.mul_pos hkposI hEpos) hzpos
        have hlt := int_mul_lt_mul_of_pos_left hpd_lt hfac
        have eL : kI * E_I * zI * (pI * dI) = dI * E_I * (kI * pI * zI) := by grind
        have eR : kI * E_I * zI * (gI * E_I) = gI * zI * (kI * E_I * E_I) := by grind
        rw [eL, eR] at hlt
        exact hlt
      rw [hL]
      omega
    have hsec : kI * pI * zI < bI * gI * (zI - kI * (dI - gI)) :=
      int_lt_of_mul_lt_mul_left hmul_lt (Int.mul_pos hdpos hEpos)
    omega
  · by_cases hD0 : D_I = 0
    ·
      -- Case 2: Δ = 0 (g * E = p * d). First term ≥ k > 0, second term ≥ k * p * z.
      have hhp_ge : 0 ≤ hI * pI - rI * gI := by
        apply int_le_of_mul_le_mul_left (c := E_I) _ hEpos
        rw [Int.mul_zero]
        rw [hD0, Int.mul_zero] at h_hp_rg
        exact h_hp_rg
      have ht1_ge : kI ≤ kI * max 0 (1 + hI * pI - rI * gI) := by
        have h1 : (1 : Int) ≤ max 0 (1 + hI * pI - rI * gI) := by
          have : 1 ≤ 1 + hI * pI - rI * gI := by omega
          exact Int.le_trans this (Int.le_max_right 0 _)
        simpa [Int.mul_one] using int_mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ kI)
      have hzA_pos : 0 < zI * A_I := Int.mul_pos hzpos hApos
      have hterm2_pos : 0 < zI - kI * (dI - gI) := by
        apply int_lt_of_mul_lt_mul_left (c := E_I) _ hEpos
        rw [Int.mul_zero, h_z_id, hD0, Int.mul_zero, Int.sub_zero]
        exact hzA_pos
      have hmax2 : max 0 (zI - kI * (dI - gI)) = zI - kI * (dI - gI) :=
        Int.max_eq_right (by omega)
      rw [hmax2]
      have hmul_le : dI * E_I * (kI * pI * zI) ≤ dI * E_I * (bI * gI * (zI - kI * (dI - gI))) := by
        have hL : dI * E_I * (bI * gI * (zI - kI * (dI - gI))) = gI * zI * (bI * dI * A_I) := by
          have s1 : dI * E_I * (bI * gI * (zI - kI * (dI - gI))) =
              bI * dI * gI * (E_I * (zI - kI * (dI - gI))) := by
            have e1 : dI * E_I * (bI * gI * (zI - kI * (dI - gI))) =
                dI * (bI * gI) * (E_I * (zI - kI * (dI - gI))) := by
              rw [Int.mul_assoc, Int.mul_left_comm E_I (bI * gI), ← Int.mul_assoc, Int.mul_assoc]
            have e2 : dI * (bI * gI) = bI * dI * gI := by
              rw [← Int.mul_assoc, Int.mul_comm dI bI]
            rw [e1, e2]
          rw [s1, h_z_id, hD0, Int.mul_zero, Int.sub_zero]
          grind
        have hR : dI * E_I * (kI * pI * zI) = gI * zI * (kI * E_I * E_I) := by
          have hpd_eq : pI * dI = gI * E_I := by omega
          have eL : kI * E_I * zI * (pI * dI) = dI * E_I * (kI * pI * zI) := by grind
          have eR : kI * E_I * zI * (gI * E_I) = gI * zI * (kI * E_I * E_I) := by grind
          rw [← eL, hpd_eq, eR]
        rw [hL, hR]
        exact int_mul_le_mul_of_nonneg_left hbdA_I (Int.mul_nonneg (by omega) (by omega))
      have hsec : kI * pI * zI ≤ bI * gI * (zI - kI * (dI - gI)) :=
        int_le_of_mul_le_mul_left hmul_le (Int.mul_pos hdpos hEpos)
      omega
    · -- Case 3: Δ > 0 (p * d > g * E). Quadratic lower bound via B = k*E^2 / (d*A).
      have hDpos : 0 < D_I := by omega
      have hden_pos : 0 < dI * A_I * E_I := Int.mul_pos (Int.mul_pos hdpos hApos) hEpos
      -- Bound 1: dI * A_I * E_I * (kI * max 0 (1 + hp - rg)) ≥ kI * dI * A_I * (E_I + rI * D_I)
      have hb1 : kI * dI * A_I * (E_I + rI * D_I) ≤
          dI * A_I * E_I * (kI * max 0 (1 + hI * pI - rI * gI)) := by
        have h1 : 1 + hI * pI - rI * gI ≤ max 0 (1 + hI * pI - rI * gI) := Int.le_max_right 0 _
        have h2 : E_I + rI * D_I ≤ E_I * (1 + hI * pI - rI * gI) := by
          have hadd : 1 + hI * pI - rI * gI = 1 + (hI * pI - rI * gI) := by omega
          rw [hadd, Int.mul_add, Int.mul_one]
          omega
        have h3 : E_I + rI * D_I ≤ E_I * max 0 (1 + hI * pI - rI * gI) :=
          Int.le_trans h2 (int_mul_le_mul_of_nonneg_left h1 (by omega))
        have h4 := int_mul_le_mul_of_nonneg_left h3
          (Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ kI) (by omega : 0 ≤ dI)) (by omega : 0 ≤ A_I))
        have hEq : kI * dI * A_I * (E_I * max 0 (1 + hI * pI - rI * gI)) =
            dI * A_I * E_I * (kI * max 0 (1 + hI * pI - rI * gI)) := by grind
        rwa [hEq] at h4
      -- Bound 2: dI * A_I * E_I * (bI * gI * max 0 (zI - kI*(dI - gI)))
      --          ≥ kI * E_I * (pI * dI - D_I) * (zI * A_I - kI * D_I)
      have hb2 : kI * E_I * (pI * dI - D_I) * (zI * A_I - kI * D_I) ≤
          dI * A_I * E_I * (bI * gI * max 0 (zI - kI * (dI - gI))) := by
        have hpdD : pI * dI - D_I = gI * E_I := by omega
        rw [hpdD]
        by_cases ht2 : 0 ≤ zI - kI * (dI - gI)
        ·
          rw [Int.max_eq_right ht2]
          have hgz_nonneg : 0 ≤ gI * (zI * A_I - kI * D_I) := by
            rw [← h_z_id]
            exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) ht2)
          have hmul := int_mul_le_mul_of_nonneg_right hbdA_I hgz_nonneg
          have eL : kI * E_I * E_I * (gI * (zI * A_I - kI * D_I)) =
              kI * E_I * (gI * E_I) * (zI * A_I - kI * D_I) := by
            rw [← Int.mul_assoc (kI * E_I * E_I) gI (zI * A_I - kI * D_I)]
            have : kI * E_I * E_I * gI = kI * E_I * (gI * E_I) := by
              rw [Int.mul_assoc (kI * E_I) E_I gI, Int.mul_comm E_I gI]
            rw [this]
          have eR : bI * dI * A_I * (gI * (zI * A_I - kI * D_I)) =
              dI * A_I * E_I * (bI * gI * (zI - kI * (dI - gI))) := by
            rw [← h_z_id]; grind
          rw [eL, eR] at hmul
          exact hmul
        · rw [Int.max_eq_left (by omega)]
          rw [Int.mul_zero, Int.mul_zero]
          have hneg : zI * A_I - kI * D_I < 0 := by
            rw [← h_z_id]
            have ht2neg : zI - kI * (dI - gI) < 0 := by omega
            have := int_mul_lt_mul_of_pos_left ht2neg hEpos
            simpa using this
          have hpos_pref : 0 < kI * E_I * (gI * E_I) :=
            Int.mul_pos (Int.mul_pos hkposI hEpos) (Int.mul_pos hgpos hEpos)
          have := int_mul_lt_mul_of_pos_left hneg hpos_pref
          simpa using Int.le_of_lt this
      -- Key middle-term inequality: E_I * (kI * pI * dI + zI * A_I) ≤ rI * dI * A_I
      have hmid : E_I * (kI * pI * dI + zI * A_I) ≤ rI * dI * A_I := by
        apply int_le_of_mul_le_mul_left (c := E_I) _ hEpos
        have h1 : pI * (kI * E_I * E_I * dI) ≤ pI * (rI * A_I * dI) := by
          have := int_mul_le_mul_of_nonneg_right hrA_I (by omega : 0 ≤ dI)
          exact int_mul_le_mul_of_nonneg_left this (by omega)
        have h2 : zI * (E_I * E_I * A_I) ≤ zI * (rI * dI * A_I) := by
          have := int_mul_le_mul_of_nonneg_right hrd_I (by omega : 0 ≤ A_I)
          exact int_mul_le_mul_of_nonneg_left this (by omega)
        have hR : E_I * (rI * dI * A_I) = pI * (rI * A_I * dI) + zI * (rI * dI * A_I) := by
          rw [← hpz, Int.add_mul]
          have : rI * dI * A_I = rI * A_I * dI := by
            rw [Int.mul_assoc rI dI A_I, Int.mul_comm dI A_I, ← Int.mul_assoc rI A_I dI]
          rw [this]
        have hL : E_I * (E_I * (kI * pI * dI + zI * A_I)) =
            pI * (kI * E_I * E_I * dI) + zI * (E_I * E_I * A_I) := by
          rw [Int.mul_add, Int.mul_add]
          have e1 : E_I * (E_I * (kI * pI * dI)) = pI * (kI * E_I * E_I * dI) := by grind
          have e2 : E_I * (E_I * (zI * A_I)) = zI * (E_I * E_I * A_I) := by grind
          rw [e1, e2]
        rw [hL, hR]
        omega
      -- Algebraic identity for the quadratic lower bound:
      have hquad : kI * dI * A_I * (E_I + rI * D_I) +
          kI * E_I * (pI * dI - D_I) * (zI * A_I - kI * D_I) =
          dI * A_I * E_I * (kI * pI * zI) +
          kI * dI * A_I * E_I +
          kI * D_I * (rI * dI * A_I - E_I * (kI * pI * dI + zI * A_I)) +
          kI * kI * E_I * D_I * D_I := by grind
      have hpos1 : 0 < kI * dI * A_I * E_I :=
        Int.mul_pos (Int.mul_pos (Int.mul_pos hkposI hdpos) hApos) hEpos
      have hnonneg2 : 0 ≤ kI * D_I * (rI * dI * A_I - E_I * (kI * pI * dI + zI * A_I)) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have hpos3 : 0 < kI * kI * E_I * D_I * D_I :=
        Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hkposI hkposI) hEpos) hDpos) hDpos
      have htot : dI * A_I * E_I * (kI * pI * zI) <
          dI * A_I * E_I * (kI * max 0 (1 + hI * pI - rI * gI) +
            bI * gI * max 0 (zI - kI * (dI - gI))) := by
        rw [Int.mul_add]
        omega
      exact int_lt_of_mul_lt_mul_left htot hden_pos

/-! ### V24 Theorem 7.6: `k ≤ 3`, `(29) → (28)`, and `d ≥ 32` -/

/-- V24 Theorem 7.6 (p. 218): for `5 ≤ a ≤ b ≤ 2a`, `15 ≤ d`, `3d ≤ L`,
    we have `24 ≤ b`, `d ≤ b - 2`, `3 ≤ H74`, and `1 ≤ K74 ≤ 3`. -/
theorem thm76_k_le_3 {a b E d L : Nat}
    (ha : 5 ≤ a) (hab : a ≤ b) (hb2a : b ≤ 2 * a)
    (hd15 : 15 ≤ d) (h3d : 3 * d ≤ L) (hl : L + 2 = a + b) (heq : E = L + d) :
    24 ≤ b ∧ d ≤ b - 2 ∧ 3 ≤ H74 a b d ∧ 1 ≤ K74 a b E d ∧ K74 a b E d ≤ 3 := by
  have hb24 : 24 ≤ b := by omega
  have hdb : d ≤ b - 2 := by omega
  have hH3 : 3 ≤ H74 a b d := by
    unfold H74
    omega
  have hHpos : 0 < H74 a b d := by omega
  have hEpos : 0 < E := by omega
  have hk1 : 1 ≤ K74 a b E d := ceilDiv_pos hEpos hHpos
  have hE_le_3H : E ≤ 3 * H74 a b d := by
    unfold H74
    by_cases hcmp : d + (a - 3) ≤ b - 1
    · rw [Nat.min_eq_left hcmp]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega
  have hk3 : K74 a b E d ≤ 3 := ceilDiv_le_iff_le_mul hHpos hE_le_3H
  exact ⟨hb24, hdb, hH3, hk1, hk3⟩

/-- V24 Theorem 7.6 (p. 218): `(29)` implies `(28)` whenever `1 ≤ k ≤ 3` and `E = L + d`. -/
theorem thm76_cond28_of_cond29 {b E r d L k : Nat}
    (heq : E = L + d) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (h29 : Cond29 b E r d L) :
    Cond28 b E r d k := by
  obtain ⟨h2d, hbd, hrL, hrd⟩ := h29
  have hkd : k * d < E := by
    have : k * d ≤ 3 * d := Nat.mul_le_mul_right d hk3
    omega
  have hsub : L - 2 * d ≤ E - k * d := by
    have : k * d ≤ 3 * d := Nat.mul_le_mul_right d hk3
    omega
  have hkEE : k * E * E ≤ 3 * E * E :=
    Nat.mul_le_mul_right E (Nat.mul_le_mul_right E hk3)
  refine ⟨by omega, hkd, ?_, ?_, hrd⟩
  · exact Nat.le_trans hkEE (Nat.le_trans hbd (Nat.mul_le_mul_left (b * d) hsub))
  · exact Nat.le_trans hkEE (Nat.le_trans hrL (Nat.mul_le_mul_left r hsub))

/-- V24 Theorem 7.6 (p. 219): Complete analytic half for `d ≥ 32` (`5 ≤ a ≤ b ≤ 2a`, `3d ≤ L`). -/
theorem thm76_ge32 {a b c E r d L : Nat}
    (ha : 5 ≤ a) (hab : a ≤ b) (hb2a : b ≤ 2 * a)
    (hd32 : 32 ≤ d) (h3d : 3 * d ≤ L)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (hcost : c * E ≤ r * L) :
    Cond29 b E r d L ∧ Cond28 b E r d (K74 a b E d) ∧
    Thm74Inequality b c E r d L (K74 a b E d) := by
  have hL96 : 96 ≤ L := by omega
  have h2d : 2 * d < L := by omega
  have h3E : 3 * E ≤ 4 * L := by omega
  have h3L2d : L ≤ 3 * (L - 2 * d) := by omega
  have h2b : L ≤ 2 * b := by omega
  have h9E2 : 9 * (E * E) ≤ 16 * (L * L) := by
    have hm := Nat.mul_le_mul h3E h3E
    have eL : (3 * E) * (3 * E) = 9 * (E * E) := by
      rw [Nat.mul_assoc 3 E (3 * E), Nat.mul_left_comm E 3 E, ← Nat.mul_assoc 3 3 (E * E)]
    have eR : (4 * L) * (4 * L) = 16 * (L * L) := by
      rw [Nat.mul_assoc 4 L (4 * L), Nat.mul_left_comm L 4 L, ← Nat.mul_assoc 4 4 (L * L)]
    omega
  have h3EE : 9 * (E * E) = 3 * (3 * E * E) := by
    rw [Nat.mul_assoc 3 E E, ← Nat.mul_assoc 3 3 (E * E)]
  -- (29.1): 3 * E^2 ≤ b * d * (L - 2d)
  have h29_1 : 3 * E * E ≤ b * d * (L - 2 * d) := by
    have h2 : 32 * (L * L) ≤ 2 * b * d * (3 * (L - 2 * d)) := by
      have hbd1 : 32 * L ≤ 2 * b * d := by
        have m1 : L * 32 ≤ (2 * b) * d := Nat.mul_le_mul h2b hd32
        rw [Nat.mul_comm L 32] at m1
        exact m1
      have m2 : (32 * L) * L ≤ (2 * b * d) * (3 * (L - 2 * d)) := Nat.mul_le_mul hbd1 h3L2d
      rw [Nat.mul_assoc 32 L L] at m2
      exact m2
    have h3 : 2 * b * d * (3 * (L - 2 * d)) = 6 * (b * d * (L - 2 * d)) := by
      rw [Nat.mul_left_comm (2 * b * d) 3 (L - 2 * d),
          Nat.mul_assoc 2 b d, ← Nat.mul_assoc 3 (2 * (b * d)) (L - 2 * d),
          ← Nat.mul_assoc 3 2 (b * d), Nat.mul_assoc 6 (b * d) (L - 2 * d)]
    omega
  -- Lower bound on ab: (2a - b)(2b - a) ≥ 0 ⇒ 9 * ab ≥ 2 * (a + b)^2 ≥ 2 * L^2
  have h9ab : 2 * (L * L) ≤ 9 * (a * b) := by
    have h2ab_ge : 2 * a * a + 2 * b * b ≤ 5 * (a * b) := by
      have hI : (0 : Int) ≤ (2 * (a : Int) - (b : Int)) * (2 * (b : Int) - (a : Int)) :=
        Int.mul_nonneg (by omega) (by omega)
      have hExp : (2 * (a : Int) - (b : Int)) * (2 * (b : Int) - (a : Int)) =
          5 * ((a : Int) * (b : Int)) - (2 * (a : Int) * (a : Int) + 2 * (b : Int) * (b : Int)) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have s1 : 2 * (a : Int) * (2 * (b : Int)) = 4 * ((a : Int) * (b : Int)) := by
          rw [Int.mul_assoc 2 (a : Int) (2 * (b : Int)),
              Int.mul_left_comm (a : Int) 2 (b : Int),
              ← Int.mul_assoc 2 2 ((a : Int) * (b : Int))]
          rfl
        have s3 : (b : Int) * (2 * (b : Int)) = 2 * (b : Int) * (b : Int) := by
          rw [Int.mul_left_comm (b : Int) 2 (b : Int), ← Int.mul_assoc 2 (b : Int) (b : Int)]
        have s4 : (b : Int) * (a : Int) = (a : Int) * (b : Int) := Int.mul_comm (b : Int) (a : Int)
        omega
      have hLeI : 2 * (a : Int) * (a : Int) + 2 * (b : Int) * (b : Int) ≤ 5 * ((a : Int) * (b : Int)) := by
        omega
      have hLeN : ((2 * a * a + 2 * b * b : Nat) : Int) ≤ ((5 * (a * b) : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul]
        exact hLeI
      exact Int.ofNat_le.mp hLeN
    have hLab : L ≤ a + b := by omega
    have hLL : L * L ≤ (a + b) * (a + b) := Nat.mul_le_mul hLab hLab
    have hsq : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : b * a = a * b := Nat.mul_comm b a
      omega
    have h2sq : 2 * ((a + b) * (a + b)) = 2 * a * a + 2 * b * b + 4 * (a * b) := by
      rw [hsq, Nat.mul_add, Nat.mul_add]
      have e1 : 2 * (a * a) = 2 * a * a := (Nat.mul_assoc 2 a a).symm
      have e2 : 2 * (b * b) = 2 * b * b := (Nat.mul_assoc 2 b b).symm
      have e3 : 2 * (2 * (a * b)) = 4 * (a * b) := (Nat.mul_assoc 2 2 (a * b)).symm
      omega
    omega
  -- 24 * r ≥ 5 * L^2
  have h24r : 5 * (L * L) ≤ 24 * r := by
    have h72ab : 16 * (L * L) ≤ 72 * (a * b) := by
      have := Nat.mul_le_mul_left 8 h9ab
      rw [← Nat.mul_assoc 8 2 (L * L), ← Nat.mul_assoc 8 9 (a * b)] at this
      exact this
    have h72E : 72 * E ≤ 96 * L := by
      have := Nat.mul_le_mul_left 24 h3E
      rw [← Nat.mul_assoc 24 3 E, ← Nat.mul_assoc 24 4 L] at this
      exact this
    have h96L : 96 * L ≤ L * L := Nat.mul_le_mul_right L hL96
    have h72vol : 72 * r + 72 * E = 72 * (a * b) := by
      rw [← Nat.mul_add, hvol]
    omega
  -- (29.2): 3 * E^2 ≤ r * (L - 2d)
  have h29_2 : 3 * E * E ≤ r * (L - 2 * d) := by
    have h2 : 5 * (L * L) * L ≤ 24 * r * (3 * (L - 2 * d)) := Nat.mul_le_mul h24r h3L2d
    have h3 : 5 * 96 * (L * L) ≤ 5 * (L * L) * L := by
      have m := Nat.mul_le_mul_left (5 * (L * L)) hL96
      have : 5 * (L * L) * 96 = 5 * 96 * (L * L) := by
        rw [Nat.mul_assoc 5 (L * L) 96, Nat.mul_comm (L * L) 96, ← Nat.mul_assoc 5 96 (L * L)]
      omega
    have h4 : 24 * r * (3 * (L - 2 * d)) = 72 * (r * (L - 2 * d)) := by
      rw [Nat.mul_left_comm (24 * r) 3 (L - 2 * d),
          ← Nat.mul_assoc 3 (24 * r) (L - 2 * d),
          ← Nat.mul_assoc 3 24 r, Nat.mul_assoc 72 r (L - 2 * d)]
    omega
  -- (29.3): E^2 ≤ r * d
  have h29_3 : E * E ≤ r * d := by
    have h2 : 5 * (L * L) * 32 ≤ 24 * r * d := Nat.mul_le_mul h24r hd32
    have h3 : 24 * r * d = 24 * (r * d) := Nat.mul_assoc 24 r d
    omega
  have h29 : Cond29 b E r d L := ⟨h2d, h29_1, h29_2, h29_3⟩
  obtain ⟨_, _, _, hk1, hk3⟩ := thm76_k_le_3 ha hab hb2a (by omega) h3d hl heq
  have h28 : Cond28 b E r d (K74 a b E d) := thm76_cond28_of_cond29 heq hk1 hk3 h29
  exact ⟨h29, h28, cor75_of_cond28 heq (by omega) hcost h28⟩

/-! ### Exact F2 residual box closure (`501 ≤ b`, `2b < 3a`, `a ≤ b`) -/

/-- Exact U2 parameter extraction on F2 (`501 ≤ b`, `2b < 3a`, `a ≤ b`):
    `Bounds986` at `j = 17` gives `15d < L`, and `E < d²` gives `d ≥ 30`.
    In particular, all `d ≤ 29` cases (including Thm 6.53/6.80/6.88 and all 606
    forms of Appendix M.3, whose largest `d` is `d = 27` with `b ≤ 44`) are
    completely vacuous on F2. -/
theorem f2_params {a b E d L : Nat}
    (hab : a ≤ b) (hb : 501 ≤ b) (hba : 2 * b < 3 * a)
    (hl : L + 2 = a + b) (heq : E = L + d)
    (hb986 : Bounds986 a b d L) (hsq : E < d * d) :
    335 ≤ a ∧ b ≤ 2 * a ∧ 834 ≤ L ∧ 30 ≤ d ∧ 15 * d < L ∧ 3 * d ≤ L ∧ d ≤ b - 2 := by
  have ha335 : 335 ≤ a := by omega
  have hb2a : b ≤ 2 * a := by omega
  have hL834 : 834 ≤ L := by omega
  have hd30 : 30 ≤ d := by
    by_cases h : 30 ≤ d
    · exact h
    · have hd29 : d ≤ 29 := by omega
      have hmul : d * d ≤ 29 * d := Nat.mul_le_mul_right d hd29
      omega
  have h15d : 15 * d < L := hb986 17 (by decide) (by omega) (by omega)
  have h3d : 3 * d ≤ L := by omega
  have hdb : d ≤ b - 2 := by omega
  exact ⟨ha335, hb2a, hL834, hd30, h15d, h3d, hdb⟩

/-- F2 directly satisfies `(29)` for ALL `d ≥ 30` (including `d = 30, 31`),
    with no need for Corollary 6.64 or Appendix M.3. -/
theorem f2_cond29 {a b E r d L : Nat}
    (hab : a ≤ b) (hb : 501 ≤ b) (hba : 2 * b < 3 * a)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (hb986 : Bounds986 a b d L) (hsq : E < d * d) :
    Cond29 b E r d L := by
  obtain ⟨_, _, hL834, hd30, h15d, _, _⟩ :=
    f2_params hab hb hba hl heq hb986 hsq
  have h2d : 2 * d < L := by omega
  have h15E : 15 * E ≤ 16 * L := by omega
  have h15L2d : 13 * L ≤ 15 * (L - 2 * d) := by omega
  have h2b : L ≤ 2 * b := by omega
  have hE2 : 225 * (E * E) ≤ 256 * (L * L) := by
    have hm := Nat.mul_le_mul h15E h15E
    have eL : (15 * E) * (15 * E) = 225 * (E * E) := by
      rw [Nat.mul_assoc 15 E (15 * E), Nat.mul_left_comm E 15 E, ← Nat.mul_assoc 15 15 (E * E)]
    have eR : (16 * L) * (16 * L) = 256 * (L * L) := by
      rw [Nat.mul_assoc 16 L (16 * L), Nat.mul_left_comm L 16 L, ← Nat.mul_assoc 16 16 (L * L)]
    omega
  have h75EE : 225 * (E * E) = 75 * (3 * E * E) := by
    rw [Nat.mul_assoc 3 E E, ← Nat.mul_assoc 75 3 (E * E)]
  -- (29.1): 3 * E^2 ≤ b * d * (L - 2d)
  have h29_1 : 3 * E * E ≤ b * d * (L - 2 * d) := by
    have hbd1 : 15 * L ≤ b * d := by
      have m1 : L * 30 ≤ (2 * b) * d := Nat.mul_le_mul h2b hd30
      have e1 : (2 * b) * d = 2 * (b * d) := Nat.mul_assoc 2 b d
      omega
    have hbd2 : 15 * L * (13 * L) ≤ b * d * (15 * (L - 2 * d)) := Nat.mul_le_mul hbd1 h15L2d
    have eL : 15 * L * (13 * L) = 195 * (L * L) := by
      rw [Nat.mul_assoc 15 L (13 * L), Nat.mul_left_comm L 13 L, ← Nat.mul_assoc 15 13 (L * L)]
    have eR : b * d * (15 * (L - 2 * d)) = 15 * (b * d * (L - 2 * d)) := by
      rw [Nat.mul_left_comm (b * d) 15 (L - 2 * d)]
    omega
  -- Lower bound on r: 7 * r ≥ L^2
  have h7r : L * L ≤ 7 * r := by
    have h3a : L ≤ 3 * a := by omega
    have h6ab : L * L ≤ 6 * (a * b) := by
      have m := Nat.mul_le_mul h3a h2b
      have eR : (3 * a) * (2 * b) = 6 * (a * b) := by
        rw [Nat.mul_assoc 3 a (2 * b), Nat.mul_left_comm a 2 b, ← Nat.mul_assoc 3 2 (a * b)]
      omega
    have h6E : 6 * E ≤ 7 * L := by omega
    have h49L : 49 * L ≤ L * L := Nat.mul_le_mul_right L (by omega : 49 ≤ L)
    have h42vol : 42 * r + 42 * E = 42 * (a * b) := by rw [← Nat.mul_add, hvol]
    omega
  -- (29.2): 3 * E^2 ≤ r * (L - 2d)
  have h29_2 : 3 * E * E ≤ r * (L - 2 * d) := by
    have m1 : (L * L) * (13 * L) ≤ (7 * r) * (15 * (L - 2 * d)) := Nat.mul_le_mul h7r h15L2d
    have m2 : (L * L) * (13 * 834) ≤ (L * L) * (13 * L) :=
      Nat.mul_le_mul_left (L * L) (Nat.mul_le_mul_left 13 hL834)
    have eR : (7 * r) * (15 * (L - 2 * d)) = 105 * (r * (L - 2 * d)) := by
      rw [Nat.mul_assoc 7 r (15 * (L - 2 * d)), Nat.mul_left_comm r 15 (L - 2 * d),
          ← Nat.mul_assoc 7 15 (r * (L - 2 * d))]
    omega
  -- (29.3): E^2 ≤ r * d
  have h29_3 : E * E ≤ r * d := by
    have m1 : (L * L) * 30 ≤ (7 * r) * d := Nat.mul_le_mul h7r hd30
    have eR : (7 * r) * d = 7 * (r * d) := Nat.mul_assoc 7 r d
    omega
  exact ⟨h2d, h29_1, h29_2, h29_3⟩

/-- Main F2 theorem: EVERY `(a, b, c)` in the F2 residual box (`501 ≤ b`, `2b < 3a`, `a ≤ b`)
    satisfying the active U2 scope bounds (`Bounds986`, `E < d²`, `r + E = ab`, `c*E ≤ r*L`)
    unconditionally satisfies `2 ≤ d ≤ b - 2`, `K74 ≤ 3`, and V24 Theorem 7.4's
    integer test `(26)` (`Thm74Inequality`). -/
theorem f2_thm74 {a b c E r d L : Nat}
    (hab : a ≤ b) (hb : 501 ≤ b) (hba : 2 * b < 3 * a)
    (hl : L + 2 = a + b) (heq : E = L + d) (hvol : r + E = a * b)
    (hcost : c * E ≤ r * L)
    (hb986 : Bounds986 a b d L) (hsq : E < d * d) :
    2 ≤ d ∧ d ≤ b - 2 ∧ K74 a b E d ≤ 3 ∧ Thm74Inequality b c E r d L (K74 a b E d) := by
  obtain ⟨_, hb2a, _, hd30, _, h3d, hdb⟩ :=
    f2_params hab hb hba hl heq hb986 hsq
  obtain ⟨_, _, _, hk1, hk3⟩ :=
    thm76_k_le_3 (by omega) hab hb2a (by omega) h3d hl heq
  have h29 := f2_cond29 hab hb hba hl heq hvol hb986 hsq
  have h28 := thm76_cond28_of_cond29 heq hk1 hk3 h29
  exact ⟨by omega, hdb, hk3, cor75_of_cond28 heq (by omega) hcost h28⟩

#print axioms cor75_of_cond28
#print axioms thm76_k_le_3
#print axioms thm76_cond28_of_cond29
#print axioms thm76_ge32
#print axioms f2_params
#print axioms f2_cond29
#print axioms f2_thm74

end RectangularH3.GeminiU2.F2Core
