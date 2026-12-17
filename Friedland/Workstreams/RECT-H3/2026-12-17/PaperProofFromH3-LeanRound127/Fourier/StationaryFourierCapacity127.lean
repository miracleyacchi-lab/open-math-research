import Mathlib.Tactic.Linarith

/-!
# Exact batch capacity for the stationary Fourier argument

This is the numerical dependency of the stationary Fourier construction.
It certifies that legal disjoint third-axis blocks can house all critical labels.
The corrected estimate works for a ≥ 10, including the required a ≥ 48 case.
It neither constructs the projected pure second arms nor proves their injectivity.
-/
namespace RectangularH3.FortyEight.Mixed

def fourierWidths (c d : ℕ) : List ℕ :=
  if c % d = 0 then List.replicate (c / d) d
  else c % d :: List.replicate (c / d) d

private theorem fourierWidths_sum (c d : ℕ) : (fourierWidths c d).sum = c := by
  have hn : c % d + c / d * d = c := by
    simpa only [mul_comm d (c / d)] using Nat.mod_add_div c d
  unfold fourierWidths
  split
  · rename_i h
    simpa only [List.sum_replicate_nat, h, zero_add] using hn
  · simpa only [List.sum_cons, List.sum_replicate_nat] using hn

private theorem fourierWidths_mem {c d e : ℕ} (hd : 0 < d)
    (he : e ∈ fourierWidths c d) : 0 < e ∧ e ≤ d := by
  unfold fourierWidths at he
  split at he
  · have h := List.eq_of_mem_replicate he
    omega
  · simp only [List.mem_cons] at he
    rcases he with h | h
    · subst e
      exact ⟨Nat.pos_of_ne_zero (by assumption), (Nat.mod_lt _ hd).le⟩
    · have h' := List.eq_of_mem_replicate h
      omega

private theorem fourierWidths_length {c d n : ℕ} (hd : 0 < d)
    (hn : c < n * d) : (fourierWidths c d).length ≤ n := by
  have hdiv := (Nat.div_lt_iff_lt_mul hd).mpr hn
  unfold fourierWidths
  split <;> simp only [List.length_replicate, List.length_cons] <;> omega

private theorem fourier_floor_loss (b E : ℕ) (xs : List ℕ) (hb : 0 < b) :
    xs.sum * E ≤ b * ((xs.map fun e => e * E / b).sum + xs.length) := by
  induction xs with
  | nil => simp
  | cons e xs IH =>
    have he := Nat.lt_mul_div_succ (e * E) hb
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    nlinarith only [IH, he]

/-- The exact arithmetic promised by the corrected stationary Fourier capacity paragraph.
The width condition expresses the two alternatives of the one-batch coded-arm
construction; the final inequality is a capacity for the true number of labels. -/
theorem stationary_fourier_capacity {a b c : ℕ}
    (ha : 10 ≤ a) (hab : a ≤ b) (hc : a + b - 2 < c)
    (hstrict : c < (a - 1) * (b - 1)) :
    let L := a + b - 2
    let E := a * b * L / (L + c)
    let R := a * b - E
    let q := E / b
    0 < q ∧ ∃ xs : List ℕ, xs.sum = c ∧
      (∀ e ∈ xs, 0 < e ∧ e ≤ b ∧
        (2 * q + 3 ≤ a ∨ (e < b ∧ q * e ≤ b ∧ q + 3 ≤ a)) ∧
        (e * E / b) / e = q ∧ e * E / b < R) ∧
      R ≤ (xs.map fun e => e * E / b).sum := by
  dsimp only
  let L := a + b - 2
  let E := a * b * L / (L + c)
  let R := a * b - E
  let q := E / b
  change 0 < q ∧ ∃ xs : List ℕ, xs.sum = c ∧
      (∀ e ∈ xs, 0 < e ∧ e ≤ b ∧
        (2 * q + 3 ≤ a ∨ (e < b ∧ q * e ≤ b ∧ q + 3 ≤ a)) ∧
        (e * E / b) / e = q ∧ e * E / b < R) ∧
      R ≤ (xs.map fun e => e * E / b).sum
  have hb : 0 < b := by omega
  have hL : L + 2 = a + b := by dsimp [L]; omega
  have hL0 : 0 < L := by omega
  have hL2 : L < 2 * b := by omega
  have hLc : L < c := hc
  have hLc0 : 0 < L + c := by omega
  have habprod : L + c < a * b := by
    have ha' : (a - 1) + 1 = a := by omega
    have hb' : (b - 1) + 1 = b := by omega
    nlinarith only [hstrict, congrArg (fun x => x * (b - 1)) ha',
      congrArg (fun x => a * x) hb', hL]
  have heL : (L + c) * E ≤ a * b * L := Nat.mul_div_le _ _
  have hes : a * b * L < (L + c) * (E + 1) := Nat.lt_mul_div_succ _ hLc0
  have hEhalf : 2 * E < a * b := by
    by_contra! h
    have he0 : 0 < E := by
      have h0 : 0 < a * b := Nat.mul_pos (by omega) hb
      omega
    have h1 := Nat.mul_le_mul_right L h
    have h2 := Nat.mul_le_mul_right E (show 2 * L + 1 ≤ L + c by omega)
    nlinarith only [he0, h1, h2, heL]
  have hRsum : R + E = a * b := by dsimp [R]; omega
  have hER : E < R := by omega
  have hqE : b * q ≤ E := Nat.mul_div_le _ _
  have hqSmall : 2 * q < a := by
    by_contra! h
    have h := Nat.mul_le_mul_left b h
    nlinarith only [h, hqE, hEhalf]
  have hqCorrect : q * (L + c) ≤ a * L := by
    have h := Nat.mul_le_mul_right (L + c) hqE
    have h' : b * (q * (L + c)) ≤ b * (a * L) := by
      nlinarith only [h, heL]
    exact Nat.le_of_mul_le_mul_left h' hb
  have hbudget : b * (R + 3 * a) ≤ c * E := by
    have hs := Nat.mul_le_mul_right R (show b + 8 ≤ L by omega)
    have hprod := congrArg (fun x => L * x) hRsum
    nlinarith only [hes, hprod, hs, hRsum, hEhalf, habprod]
  have hquot {e : ℕ} (he : 0 < e) : (e * E / b) / e = q := by
    rw [Nat.div_div_eq_div_mul, mul_comm b e, Nat.mul_div_mul_left _ _ he]
  have hload {e : ℕ} (he : e ≤ b) : e * E / b < R := by
    exact (Nat.div_lt_iff_lt_mul hb).mpr (by
      have h := Nat.mul_le_mul_right E he
      have h' := Nat.mul_lt_mul_of_pos_left hER hb
      nlinarith only [h, h'])
  have hq0 : 0 < q := by
    have he : L ≤ E := (Nat.le_div_iff_mul_le hLc0).mpr (by
      have t := Nat.mul_le_mul_right L habprod.le
      simpa only [mul_comm (L + c) L] using t)
    have hbq : 1 ≤ q := (Nat.le_div_iff_mul_le hb).mpr (by
      simp only [one_mul]
      omega)
    omega
  refine ⟨hq0, ?_⟩
  by_cases hwide : 2 * q + 3 ≤ a
  · refine ⟨fourierWidths c b, fourierWidths_sum c b, ?_, ?_⟩
    · intro e he
      obtain ⟨he0, heb⟩ := fourierWidths_mem hb he
      exact ⟨he0, heb, Or.inl hwide, hquot he0, hload heb⟩
    · have hcb := Nat.mod_add_div c b
      have he := Nat.lt_mul_div_succ ((c % b) * E) hb
      have hcbE := congrArg (fun t => t * E) hcb
      have hmul : b * E / b = E := by rw [mul_comm, Nat.mul_div_left _ hb]
      unfold fourierWidths
      split
      · rename_i h0
        simp only [List.map_replicate, List.sum_replicate_nat, hmul]
        have hmul0 : c % b * E = 0 := by rw [h0, zero_mul]
        by_contra! hh
        have hh' := Nat.mul_lt_mul_of_pos_left hh hb
        nlinarith only [hbudget, hcbE, hh', hmul0]
      · simp only [List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate_nat, hmul]
        by_contra! hh
        have hh' := Nat.mul_le_mul_left b (show (c % b * E / b + c / b * E) + 1 ≤ R by omega)
        nlinarith only [hbudget, hcbE, hh', he]
  · have hq2 : 2 ≤ q := by omega
    let d := b / q
    have hd2 : 2 ≤ d := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
    have hd0 : 0 < d := by omega
    have hdBound : q * d ≤ b := Nat.mul_div_le _ _
    have hdb : d < b := by
      have h := Nat.mul_le_mul_right d hq2
      nlinarith only [hdBound, h, hd0]
    have hbFloor : b < q * (d + 1) := Nat.lt_mul_div_succ _ hq0
    have hbqd : 2 * b < 3 * q * d := by
      have h := Nat.mul_le_mul_left q (show 2 * (d + 1) ≤ 3 * d by omega)
      nlinarith only [hbFloor, h]
    have hlen : (fourierWidths c d).length ≤ 3 * a := by
      apply fourierWidths_length hd0
      have h1 := Nat.mul_lt_mul_of_pos_left hL2 (show 0 < a by omega)
      have h2 := Nat.mul_lt_mul_of_pos_left hbqd (show 0 < a by omega)
      have h3 : q * c < q * (3 * a * d) := by
        nlinarith only [hqCorrect, h1, h2, Nat.zero_le (q * L)]
      exact Nat.lt_of_mul_lt_mul_left h3
    refine ⟨fourierWidths c d, fourierWidths_sum c d, ?_, ?_⟩
    · intro e he
      obtain ⟨he0, hed⟩ := fourierWidths_mem hd0 he
      have heb : e < b := lt_of_le_of_lt hed hdb
      have hqe : q * e ≤ b := le_trans (Nat.mul_le_mul_left q hed) hdBound
      exact ⟨he0, heb.le, Or.inr ⟨heb, hqe, by omega⟩, hquot he0, hload heb.le⟩
    · have hsum := fourier_floor_loss b E (fourierWidths c d) hb
      rw [fourierWidths_sum] at hsum
      have hL := Nat.mul_le_mul_left b hlen
      by_contra! hh
      have hh' := Nat.mul_lt_mul_of_pos_left hh hb
      nlinarith only [hbudget, hsum, hL, hh']

/-- Complementary floor and ceiling at the literal critical rank. -/
theorem fourier_count_critical {a b c : ℕ} (ha : 10 ≤ a) (hab : a ≤ b) :
    let L := a + b - 2
    a * b - (a * b * L / (L + c)) = (a * b * c + (L + c) - 1) / (L + c) := by
  dsimp only
  let L := a + b - 2
  let d := L + c
  let E := a * b * L / d
  let R := a * b - E
  change R = (a * b * c + d - 1) / d
  have hL : 0 < L := by dsimp [L]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have he : d * E ≤ a * b * L := Nat.mul_div_le _ _
  have hs : a * b * L < d * (E + 1) := Nat.lt_mul_div_succ _ hd
  have hEd : E ≤ a * b := by
    have h := Nat.mul_le_mul_left (a * b) (show L ≤ d by dsimp [d]; omega)
    apply Nat.le_of_mul_le_mul_left _ hd
    nlinarith only [he, h]
  have hsum : E + R = a * b := by dsimp [R]; omega
  have ht := congrArg (fun z => d * z) hsum
  have htd := congrArg (fun z => a * b * z) (show d = L + c from rfl)
  have h₁ : d * R < a * b * c + d := by nlinarith only [hs, ht, htd]
  have h₂ : a * b * c ≤ d * R := by nlinarith only [he, ht, htd]
  apply le_antisymm
  · apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_comm R d]
    omega
  · have h₃ : a * b * c + d - 1 < (R + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul, mul_comm R d]
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr h₃)

/-- Fill the available batches with *exactly* the critical number of labels.
This settles the allocation of counts, not the linear independence of their images. -/
theorem stationary_fourier_critical_allocation {a b c : ℕ}
    (ha : 10 ≤ a) (hab : a ≤ b) (hc : a + b - 2 < c)
    (hstrict : c < (a - 1) * (b - 1)) :
    let L := a + b - 2
    let E := a * b * L / (L + c)
    let R := (a * b * c + (L + c) - 1) / (L + c)
    let q := E / b
    0 < q ∧ ∃ xs loads : List ℕ, xs.sum = c ∧ loads.sum = R ∧
      (∀ e ∈ xs, 0 < e ∧ e ≤ b ∧
        (2 * q + 3 ≤ a ∨ (e < b ∧ q * e ≤ b ∧ q + 3 ≤ a)) ∧
        (e * E / b) / e = q ∧ e * E / b < R) ∧
      List.Forall₂ (· ≤ ·) loads (xs.map fun e => e * E / b) := by
  have fill (caps : List ℕ) (n : ℕ) (hn : n ≤ caps.sum) :
      ∃ loads : List ℕ, loads.sum = n ∧ List.Forall₂ (· ≤ ·) loads caps := by
    induction caps generalizing n with
    | nil =>
      simp only [List.sum_nil, Nat.le_zero] at hn
      subst n
      exact ⟨[], rfl, .nil⟩
    | cons k caps ih =>
      simp only [List.sum_cons] at hn
      obtain ⟨tail, ht, hcap⟩ := ih (n - k) (by omega)
      refine ⟨min n k :: tail, ?_, .cons (min_le_right _ _) hcap⟩
      simp only [List.sum_cons, ht]
      omega
  dsimp only
  rw [← fourier_count_critical (c := c) ha hab]
  obtain ⟨hq, xs, hx, hvalid, hcapacity⟩ := stationary_fourier_capacity ha hab hc hstrict
  obtain ⟨loads, hl, hcap⟩ := fill _ _ hcapacity
  exact ⟨hq, xs, loads, hx, hl, hvalid, hcap⟩

#print axioms stationary_fourier_capacity
#print axioms fourier_count_critical
#print axioms stationary_fourier_critical_allocation
end RectangularH3.FortyEight.Mixed
