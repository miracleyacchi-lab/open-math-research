/-
  Stage 15 (Gemini): Pure Lean 4.33.1 arithmetic core for eliminating
  a ≥ 12, b ≥ 501, 3*a ≤ 2*b (and in particular ALL a ≥ 12, b ≥ 3500)
  from RestObligation2 via ThirdV.Corr715 (ready1241), paid1127, bounds986,
  residual40, and sq_of_S.

  Zero external dependencies (pure Lean 4.33.1 Init).
  Strict verification flags:
    lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000
-/
namespace RectangularH3.GeminiU2.Core

/-- Standard ceiling division on `Nat`, definitionally matching Mathlib's `Nat.ceilDiv`. -/
def ceilDiv (x y : Nat) : Nat := (x + y - 1) / y

/-- Exact counterpart of `RectangularH3.ThirdV.K715`. -/
def K715 (E r d L : Nat) : Nat :=
  max (ceilDiv (E * E) (d * L)) (ceilDiv (E * r) (d * (r - E)))

/-- Exact counterpart of `RectangularH3.ThirdV.Corr715`. -/
def Corr715 (a b E r d L : Nat) : Prop :=
  let k := K715 E r d L
  let t := ceilDiv k (a - 2)
  let D := d + (a - 2)
  d ≤ L ∧ 2 * E ≤ r ∧ t * D ≤ b - k ∧ D + t * d ≤ b - k

/-- Exact counterpart of `RectangularH3.Reduction980.bounds986` (parameterized by `d, L`). -/
def Bounds986 (a b d L : Nat) : Prop :=
  ∀ j : Nat, 5 ≤ j → j + 8 ≤ a → 3 * j * j + 5 * j ≤ 2 * b → (j - 2) * d < L

theorem ceilDiv_mul_lt (x y : Nat) (hy : 0 < y) : ceilDiv x y * y < x + y := by
  unfold ceilDiv
  have h := Nat.div_mul_le_self (x + y - 1) y
  omega

theorem ceilDiv_eq_one_of_le (x y : Nat) (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    ceilDiv x y = 1 := by
  unfold ceilDiv
  have hge : 1 ≤ (x + y - 1) / y := (Nat.le_div_iff_mul_le hy).mpr (by omega)
  have hlt : (x + y - 1) / y < 2 := (Nat.div_lt_iff_lt_mul hy).mpr (by omega)
  omega

theorem ceilDiv_le_one_of_le (x y : Nat) (hy : 0 < y) (hxy : x ≤ y) :
    ceilDiv x y ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    unfold ceilDiv
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    omega
  · rw [ceilDiv_eq_one_of_le x y (by omega) hy hxy]
    exact Nat.le_refl 1

private theorem mul_lt_of_mul_lt_right {x y z : Nat} (h : x * z < y * z) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · exfalso
    have hge : y * z ≤ x * z := Nat.mul_le_mul_right z (by omega)
    omega

/-- Case 1: `12 ≤ a ≤ 24`, `501 ≤ b`, `10 * d < 3 * L` (from `¬ paid1127`), `E < d^2`. -/
theorem corr_a12_12_24 {a b d L E r : Nat}
    (ha : 12 ≤ a) (ha' : a ≤ 24) (hb : 501 ≤ b)
    (hl : L + 2 = a + b) (hE : E = L + d) (hr : r + E = a * b)
    (hpaid : 10 * d < 3 * L) (hsq : E < d * d) :
    Corr715 a b E r d L := by
  have Lpos : 0 < L := by omega
  have d23 : 23 ≤ d := by
    by_cases h : 23 ≤ d
    · exact h
    · exfalso
      have hle : d * d ≤ 22 * 22 := Nat.mul_le_mul (by omega) (by omega)
      omega
  have dpos : 0 < d := by omega
  have r7 : 7 * E ≤ r := by
    have hab : 12 * b ≤ a * b := Nat.mul_le_mul_right b ha
    omega
  have rE : 0 < r - E := by omega
  let k1 := ceilDiv (E * E) (d * L)
  let k2 := ceilDiv (E * r) (d * (r - E))
  have b1 : k1 * (d * L) < E * E + d * L :=
    ceilDiv_mul_lt (E * E) (d * L) (Nat.mul_pos dpos Lpos)
  have b2 : k2 * (d * (r - E)) < E * r + d * (r - E) :=
    ceilDiv_mul_lt (E * r) (d * (r - E)) (Nat.mul_pos dpos rE)
  have kd1 : 6 * (k1 * d) < 7 * L + 20 * d := by
    have dd : 3 * (d * d) ≤ d * L := by
      calc 3 * (d * d) = d * (3 * d) := Nat.mul_left_comm 3 d d
        _ ≤ d * L := Nat.mul_le_mul_left d (by omega)
    have ee : E * E = L * L + 2 * (d * L) + d * d := by
      rw [hE]
      calc (L + d) * (L + d) = L * L + L * d + (d * L + d * d) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        _ = L * L + 2 * (d * L) + d * d := by
            have hcomm : L * d = d * L := Nat.mul_comm L d
            omega
    have hmul : (6 * (k1 * d)) * L < (7 * L + 20 * d) * L := by
      have lhs_eq : (6 * (k1 * d)) * L = 6 * (k1 * (d * L)) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
      have rhs_eq : (7 * L + 20 * d) * L = 7 * (L * L) + 20 * (d * L) := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      rw [lhs_eq, rhs_eq]
      omega
    exact mul_lt_of_mul_lt_right hmul
  have kd2 : 6 * (k2 * d) < 7 * L + 20 * d := by
    have er : E * r = E * (r - E) + E * E := by
      calc E * r = E * ((r - E) + E) := by congr 1; omega
        _ = E * (r - E) + E * E := Nat.mul_add E (r - E) E
    have ee : 6 * (E * E) ≤ E * (r - E) := by
      have h6 : 6 * E ≤ r - E := by omega
      calc 6 * (E * E) = E * (6 * E) := Nat.mul_left_comm 6 E E
        _ ≤ E * (r - E) := Nat.mul_le_mul_left E h6
    have hmul : (6 * (k2 * d)) * (r - E) < (7 * L + 20 * d) * (r - E) := by
      have lhs_eq : (6 * (k2 * d)) * (r - E) = 6 * (k2 * (d * (r - E))) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
      have rhs_eq : (7 * L + 20 * d) * (r - E) = 7 * (E * (r - E)) + 13 * (d * (r - E)) := by
        rw [hE, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_add]
        omega
      rw [lhs_eq, rhs_eq]
      omega
    exact mul_lt_of_mul_lt_right hmul
  let k := K715 E r d L
  have kd : 6 * (k * d) < 7 * L + 20 * d := by
    show 6 * (max k1 k2 * d) < 7 * L + 20 * d
    by_cases h12 : k1 ≤ k2
    · rw [Nat.max_eq_right h12]; exact kd2
    · rw [Nat.max_eq_left (by omega)]; exact kd1
  have kL : 138 * k < 7 * L + 460 := by
    by_cases hk0 : 6 * k ≤ 20
    · omega
    · have hsub : 23 * (6 * k - 20) ≤ d * (6 * k - 20) := Nat.mul_le_mul_right (6 * k - 20) d23
      have heq : d * (6 * k) = 6 * (k * d) := by
        rw [Nat.mul_comm d (6 * k), Nat.mul_assoc]
      have hdsub : d * (6 * k - 20) = 6 * (k * d) - 20 * d := by
        rw [Nat.mul_sub, heq, Nat.mul_comm d 20]
      omega
  let t := ceilDiv k (a - 2)
  have bt : t * (a - 2) < k + (a - 2) :=
    ceilDiv_mul_lt k (a - 2) (by omega)
  have td_bound : 60 * (t * d) < 7 * L + 80 * d := by
    by_cases ht0 : t = 0
    · rw [ht0, Nat.zero_mul]; omega
    · have ht1 : (t - 1) * (a - 2) < k := by
        have hmul : t * (a - 2) = (t - 1) * (a - 2) + (a - 2) := by
          calc t * (a - 2) = ((t - 1) + 1) * (a - 2) := by congr 1; omega
            _ = (t - 1) * (a - 2) + 1 * (a - 2) := Nat.add_mul (t - 1) 1 (a - 2)
            _ = (t - 1) * (a - 2) + (a - 2) := by rw [Nat.one_mul]
        omega
      have h10 : 10 * (t - 1) < k := by
        have hle : (t - 1) * 10 ≤ (t - 1) * (a - 2) := Nat.mul_le_mul_left (t - 1) (by omega)
        omega
      have hmuld : (10 * (t - 1)) * (6 * d) ≤ k * (6 * d) :=
        Nat.mul_le_mul_right (6 * d) (by omega)
      have hlhs : (10 * (t - 1)) * (6 * d) = 60 * ((t - 1) * d) := by
        calc (10 * (t - 1)) * (6 * d) = 10 * ((t - 1) * (6 * d)) := Nat.mul_assoc _ _ _
          _ = 10 * (6 * ((t - 1) * d)) := by
              congr 1; exact Nat.mul_left_comm (t - 1) 6 d
          _ = 60 * ((t - 1) * d) := by rw [← Nat.mul_assoc]
      have hrhs : k * (6 * d) = 6 * (k * d) := Nat.mul_left_comm k 6 d
      have htd : t * d = (t - 1) * d + d := by
        calc t * d = ((t - 1) + 1) * d := by congr 1; omega
          _ = (t - 1) * d + 1 * d := Nat.add_mul (t - 1) 1 d
          _ = (t - 1) * d + d := by rw [Nat.one_mul]
      omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · show t * (d + (a - 2)) ≤ b - k
    rw [Nat.mul_add]
    omega
  · show d + (a - 2) + t * d ≤ b - k
    omega

/-- Case 2: `25 ≤ a`, `501 ≤ b`, `3 * a ≤ 2 * b`, `15 * d < L` (from `bounds986` at `j = 17`), `E < d^2`. -/
theorem corr_a12_ge25 {a b d L E r : Nat}
    (ha : 25 ≤ a) (hb : 501 ≤ b) (hba : 3 * a ≤ 2 * b)
    (hl : L + 2 = a + b) (hE : E = L + d) (hr : r + E = a * b)
    (h15 : 15 * d < L) (hsq : E < d * d) :
    Corr715 a b E r d L := by
  have Lpos : 0 < L := by omega
  have d23 : 23 ≤ d := by
    by_cases h : 23 ≤ d
    · exact h
    · exfalso
      have hle : d * d ≤ 22 * 22 := Nat.mul_le_mul (by omega) (by omega)
      omega
  have dpos : 0 < d := by omega
  have r12 : 12 * E ≤ r := by
    have hab : 25 * b ≤ a * b := Nat.mul_le_mul_right b ha
    omega
  have rE : 0 < r - E := by omega
  let k1 := ceilDiv (E * E) (d * L)
  let k2 := ceilDiv (E * r) (d * (r - E))
  have b1 : k1 * (d * L) < E * E + d * L :=
    ceilDiv_mul_lt (E * E) (d * L) (Nat.mul_pos dpos Lpos)
  have b2 : k2 * (d * (r - E)) < E * r + d * (r - E) :=
    ceilDiv_mul_lt (E * r) (d * (r - E)) (Nat.mul_pos dpos rE)
  have kd1 : 3 * (k1 * d) < 4 * L := by
    have dd : 15 * (d * d) ≤ d * L := by
      calc 15 * (d * d) = d * (15 * d) := Nat.mul_left_comm 15 d d
        _ ≤ d * L := Nat.mul_le_mul_left d (by omega)
    have ee : E * E = L * L + 2 * (d * L) + d * d := by
      rw [hE]
      calc (L + d) * (L + d) = L * L + L * d + (d * L + d * d) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        _ = L * L + 2 * (d * L) + d * d := by
            have hcomm : L * d = d * L := Nat.mul_comm L d
            omega
    have dL : 46 * (d * L) ≤ 4 * (L * L) := by
      have h46 : 46 * d ≤ 4 * L := by omega
      calc 46 * (d * L) = (46 * d) * L := (Nat.mul_assoc 46 d L).symm
        _ ≤ (4 * L) * L := Nat.mul_le_mul_right L h46
        _ = 4 * (L * L) := Nat.mul_assoc 4 L L
    have hmul : (3 * (k1 * d)) * L < (4 * L) * L := by
      have h15k : 15 * (k1 * (d * L)) < 15 * (L * L) + 46 * (d * L) := by omega
      have lhs_eq : (3 * (k1 * d)) * L = 3 * (k1 * (d * L)) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
      have rhs_eq : (4 * L) * L = 4 * (L * L) := Nat.mul_assoc 4 L L
      rw [lhs_eq, rhs_eq]
      omega
    exact mul_lt_of_mul_lt_right hmul
  have kd2 : 3 * (k2 * d) < 4 * L := by
    have er : E * r = E * (r - E) + E * E := by
      calc E * r = E * ((r - E) + E) := by congr 1; omega
        _ = E * (r - E) + E * E := Nat.mul_add E (r - E) E
    have ee : 11 * (E * E) ≤ E * (r - E) := by
      have h11 : 11 * E ≤ r - E := by omega
      calc 11 * (E * E) = E * (11 * E) := Nat.mul_left_comm 11 E E
        _ ≤ E * (r - E) := Nat.mul_le_mul_left E h11
    have hmul : (3 * (k2 * d)) * (r - E) < (4 * L) * (r - E) := by
      have h11k : 11 * (k2 * (d * (r - E))) < 12 * (L * (r - E)) + 23 * (d * (r - E)) := by
        have hEr : 11 * (E * r) ≤ 12 * (E * (r - E)) := by omega
        have hEL : E * (r - E) = L * (r - E) + d * (r - E) := by rw [hE, Nat.add_mul]
        omega
      have h23d : 23 * (d * (r - E)) ≤ 2 * (L * (r - E)) := by
        have h23 : 23 * d ≤ 2 * L := by omega
        calc 23 * (d * (r - E)) = (23 * d) * (r - E) := (Nat.mul_assoc 23 d (r - E)).symm
          _ ≤ (2 * L) * (r - E) := Nat.mul_le_mul_right (r - E) h23
          _ = 2 * (L * (r - E)) := Nat.mul_assoc 2 L (r - E)
      have lhs_eq : (3 * (k2 * d)) * (r - E) = 3 * (k2 * (d * (r - E))) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
      have rhs_eq : (4 * L) * (r - E) = 4 * (L * (r - E)) := Nat.mul_assoc 4 L (r - E)
      rw [lhs_eq, rhs_eq]
      omega
    exact mul_lt_of_mul_lt_right hmul
  let k := K715 E r d L
  have kd : 3 * (k * d) < 4 * L := by
    show 3 * (max k1 k2 * d) < 4 * L
    by_cases h12 : k1 ≤ k2
    · rw [Nat.max_eq_right h12]; exact kd2
    · rw [Nat.max_eq_left (by omega)]; exact kd1
  have kL : 69 * k < 4 * L := by
    have h23 : 23 * (3 * k) ≤ d * (3 * k) := Nat.mul_le_mul_right (3 * k) d23
    have heq : d * (3 * k) = 3 * (k * d) := by
      rw [Nat.mul_comm d (3 * k), Nat.mul_assoc]
    omega
  let t := ceilDiv k (a - 2)
  have bt : t * (a - 2) < k + (a - 2) :=
    ceilDiv_mul_lt k (a - 2) (by omega)
  have td_bound : 69 * (t * d) < 4 * L + 69 * d := by
    by_cases ht0 : t = 0
    · rw [ht0, Nat.zero_mul]; omega
    · have ht1 : (t - 1) * (a - 2) < k := by
        have hmul : t * (a - 2) = (t - 1) * (a - 2) + (a - 2) := by
          calc t * (a - 2) = ((t - 1) + 1) * (a - 2) := by congr 1; omega
            _ = (t - 1) * (a - 2) + 1 * (a - 2) := Nat.add_mul (t - 1) 1 (a - 2)
            _ = (t - 1) * (a - 2) + (a - 2) := by rw [Nat.one_mul]
        omega
      have h23a : 23 * (t - 1) < k := by
        have hle : (t - 1) * 23 ≤ (t - 1) * (a - 2) := Nat.mul_le_mul_left (t - 1) (by omega)
        omega
      have hmuld : (23 * (t - 1)) * (3 * d) ≤ k * (3 * d) :=
        Nat.mul_le_mul_right (3 * d) (by omega)
      have hlhs : (23 * (t - 1)) * (3 * d) = 69 * ((t - 1) * d) := by
        calc (23 * (t - 1)) * (3 * d) = 23 * ((t - 1) * (3 * d)) := Nat.mul_assoc _ _ _
          _ = 23 * (3 * ((t - 1) * d)) := by
              congr 1; exact Nat.mul_left_comm (t - 1) 3 d
          _ = 69 * ((t - 1) * d) := by rw [← Nat.mul_assoc]
      have hrhs : k * (3 * d) = 3 * (k * d) := Nat.mul_left_comm k 3 d
      have htd : t * d = (t - 1) * d + d := by
        calc t * d = ((t - 1) + 1) * d := by congr 1; omega
          _ = (t - 1) * d + 1 * d := Nat.add_mul (t - 1) 1 d
          _ = (t - 1) * d + d := by rw [Nat.one_mul]
      omega
  by_cases hka : k ≤ a - 2
  · have ht1 : t ≤ 1 := ceilDiv_le_one_of_le k (a - 2) (by omega) hka
    have htD : t * (d + (a - 2)) ≤ d + (a - 2) := by
      calc t * (d + (a - 2)) ≤ 1 * (d + (a - 2)) := Nat.mul_le_mul_right _ ht1
        _ = d + (a - 2) := Nat.one_mul _
    have htd1 : t * d ≤ d := by
      calc t * d ≤ 1 * d := Nat.mul_le_mul_right d ht1
        _ = d := Nat.one_mul d
    refine ⟨by omega, by omega, ?_, ?_⟩
    · show t * (d + (a - 2)) ≤ b - k
      omega
    · show d + (a - 2) + t * d ≤ b - k
      omega
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · show t * (d + (a - 2)) ≤ b - k
      rw [Nat.mul_add]
      omega
    · show d + (a - 2) + t * d ≤ b - k
      omega

/-- Unified theorem for all `12 ≤ a`, `501 ≤ b`, `3 * a ≤ 2 * b`. -/
theorem corr_a12_3a_le_2b {a b d L E r : Nat}
    (ha : 12 ≤ a) (hb : 501 ≤ b) (hba : 3 * a ≤ 2 * b)
    (hl : L + 2 = a + b) (hE : E = L + d) (hr : r + E = a * b)
    (hpaid : 10 * d < 3 * L) (hb986 : Bounds986 a b d L) (hsq : E < d * d) :
    Corr715 a b E r d L := by
  by_cases ha24 : a ≤ 24
  · exact corr_a12_12_24 ha ha24 hb hl hE hr hpaid hsq
  · have h15 : 15 * d < L := hb986 17 (by omega) (by omega) (by omega)
    exact corr_a12_ge25 (by omega) hb hba hl hE hr h15 hsq

/-- Consequence for `b ≥ 3500` using `residual40`: every `a ≥ 12, b ≥ 3500` satisfies `Corr715`. -/
theorem corr_a12_ge_3500 {a b d L E r : Nat}
    (ha : 12 ≤ a) (hb : 3500 ≤ b)
    (hl : L + 2 = a + b) (hE : E = L + d) (hr : r + E = a * b)
    (hpaid : 10 * d < 3 * L) (hb986 : Bounds986 a b d L)
    (hres40 : b < 3500 ∨ 4 * a < b ∨ d < 16) (hsq : E < d * d) :
    Corr715 a b E r d L := by
  have hd16 : 16 ≤ d := by
    by_cases h : 16 ≤ d
    · exact h
    · exfalso
      have hle : d * d ≤ 15 * 15 := Nat.mul_le_mul (by omega) (by omega)
      omega
  have h4a : 4 * a < b := by omega
  exact corr_a12_3a_le_2b ha (by omega) (by omega) hl hE hr hpaid hb986 hsq

#print axioms corr_a12_12_24
#print axioms corr_a12_ge25
#print axioms corr_a12_3a_le_2b
#print axioms corr_a12_ge_3500

end RectangularH3.GeminiU2.Core
