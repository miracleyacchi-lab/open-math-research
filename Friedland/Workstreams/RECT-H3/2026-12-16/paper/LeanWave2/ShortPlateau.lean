import Target

/-!
# Last seed of the short-axis induction (G59 §4)

A ceiling test written without division of a signed integer:
  r ≥ R_b iff a D J ≤ (2b+J)(4r + aD − 2ab).
The integer in the second factor is invariant when (b,r) is replaced
by (b+2,r+a). This both recognizes the exact width jumps and gives a
finite bound for all first widths, for any fixed first axis and fixed gap.
-/
namespace RectangularH3.ShortPlateau

open scoped Nat

def D (a u : ℕ) := a - u - 2
def J (a u : ℕ) := a + u - 2
def weight (a u : ℕ) : ℤ := (a : ℤ) * D a u * J a u
def slope (a b u r : ℕ) : ℤ := 4 * (r : ℤ) + a * D a u - 2 * a * b
def width (a b u : ℕ) : ℤ := 2 * (b : ℤ) + J a u
def cut (a b u : ℕ) : ℤ := slope a b u (expected a b (b+u)) - 4

theorem factorization (a b u r : ℕ) (hu : u+2 < a) :
    width a b u * slope a b u r - weight a u =
    4 * (((a+b+(b+u)-2 : ℕ) : ℤ) * r - (a : ℤ)*b*(b+u)) := by
  have hd : ((D a u : ℕ) : ℤ) = (a : ℤ) - u - 2 := by unfold D; omega
  have hj : ((J a u : ℕ) : ℤ) = (a : ℤ) + u - 2 := by unfold J; omega
  have he : ((a+b+(b+u)-2 : ℕ) : ℤ) = (a : ℤ)+b+(b+u)-2 := by omega
  unfold width slope weight
  rw [hd,hj,he]
  ring

theorem expected_le_iff (a b u r : ℕ) (hu : u+2 < a) :
    expected a b (b+u) ≤ r ↔ weight a u ≤ width a b u * slope a b u r := by
  unfold expected
  rw [ceilDiv_le_iff_le_mul (by omega : 0 < a + b + (b+u) - 2)]
  have h := factorization a b u r hu
  have ht : (a*b*(b+u) : ℕ) ≤ (a+b+(b+u)-2)*r ↔
      (a : ℤ)*b*(b+u) ≤ ((a+b+(b+u)-2 : ℕ) : ℤ) * r := by
    rw [← Int.ofNat_le]
    simp only [Int.natCast_mul, Int.natCast_add]
  rw [ht]
  omega

theorem weight_pos {a u : ℕ} (hu : u+2 < a) : 0 < weight a u := by
  have hd : 0 < D a u := by unfold D; omega
  have hj : 0 < J a u := by unfold J; omega
  unfold weight
  exact mul_pos (mul_pos (by omega) (by omega)) (by omega)

theorem width_pos {a b u : ℕ} (hu : u+2 < a) : 0 < width a b u := by
  unfold width J; omega

theorem shift (a b u r : ℕ) :
    slope a (b+2) u (r+a) = slope a b u r := by
  unfold slope
  simp only [Int.natCast_add]
  ring

theorem width_shift (a b u : ℕ) : width a (b+2) u = width a b u + 4 := by
  unfold width; omega

theorem critical_pos (a b u : ℕ) (hu : u+2 < a) (hab : a ≤ b) :
    0 < expected a b (b+u) := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  have hl : a*b*(b+u) ≤ (a+b+(b+u)-2) * 0 :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+(b+u)-2)).1 (le_of_eq h)
  have hp : 0 < a*b*(b+u) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  omega

theorem step_le (a b u : ℕ) (hu : u+2 < a) :
    expected a (b+2) (b+2+u) ≤ expected a b (b+u) + a := by
  have h := (expected_le_iff a b u _ hu).1 (le_refl _)
  have hs : 0 < slope a b u (expected a b (b+u)) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (weight_pos hu) h) (le_of_lt (width_pos hu))
  rw [expected_le_iff _ _ _ _ hu, shift, width_shift]
  exact h.trans (mul_le_mul_of_nonneg_right (by omega) hs.le)

theorem cut_lt (a b u : ℕ) (hu : u+2 < a) (hab : a ≤ b) :
    width a b u * cut a b u < weight a u := by
  have hp := critical_pos a b u hu hab
  have hs : slope a b u (expected a b (b+u) - 1) = cut a b u := by
    unfold cut slope; omega
  have hn : ¬ expected a b (b+u) ≤ expected a b (b+u) - 1 := by omega
  rw [expected_le_iff _ _ _ _ hu, hs] at hn
  exact lt_of_not_ge hn

/-- This detects *all* jumps, including simultaneous changes of multiple
integer thresholds. No assumption that ranks change in unit steps. -/
theorem jump_iff (a b u : ℕ) (hu : u+2 < a) :
    expected a (b+2) (b+2+u) < expected a b (b+u) + a ↔
      weight a u ≤ width a (b+2) u * cut a b u := by
  have hs : slope a (b+2) u (expected a b (b+u)+a-1) = cut a b u := by
    have he := shift a b u (expected a b (b+u))
    unfold cut slope at *
    omega
  have he : expected a (b+2) (b+2+u) < expected a b (b+u) + a ↔
      expected a (b+2) (b+2+u) ≤ expected a b (b+u) + a - 1 := by omega
  rw [he, expected_le_iff _ _ _ _ hu, hs]

/-- If the width before a jump is b, then actually 2b+J < aDJ. -/
theorem jump_bound (a b u : ℕ) (hu : u+2 < a) (hab : a ≤ b)
    (hj : weight a u ≤ width a (b+2) u * cut a b u) :
    width a b u < weight a u := by
  have hcp : 0 < cut a b u :=
    pos_of_mul_pos_right (lt_of_lt_of_le (weight_pos hu) hj) (le_of_lt (width_pos hu))
  have hend : width a b u * 1 ≤ width a b u * cut a b u :=
    mul_le_mul_of_nonneg_left (by omega) (width_pos hu).le
  rw [mul_one] at hend
  exact lt_of_le_of_lt hend (cut_lt a b u hu hab)

theorem terminal_step (a b u : ℕ) (hu : u+2 < a) (hab : a ≤ b)
    (hbig : weight a u ≤ width a b u) :
    expected a (b+2) (b+2+u) = expected a b (b+u) + a := by
  apply (step_le a b u hu).eq_of_not_lt
  intro hj
  exact (not_lt_of_ge hbig) (jump_bound a b u hu hab ((jump_iff a b u hu).1 hj))

def Seed (a b u : ℕ) : Prop :=
  b < a+2 ∨ weight a u ≤ width a b u * cut a (b-2) u

def seedCap (a u : ℕ) := a * D a u * J a u / 2 + 2

theorem seed_bound {a b u : ℕ} (hs : Seed a b u) (hu : u+2 < a) (hu₀ : 0 < u)
    (hab : a ≤ b) : b ≤ seedCap a u := by
  unfold seedCap
  have hd : 1 ≤ D a u := by unfold D; omega
  have hj : 2 ≤ J a u := by unfold J; omega
  have lower : a * 1 * 2 ≤ a * D a u * J a u :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hj
  rcases hs with hsmall | hstep
  · omega
  · by_cases h : b < a+2
    · omega
    have he : b-2+2 = b := by omega
    have hbound := jump_bound a (b-2) u hu (by omega) (by rw [he]; exact hstep)
    have hcast : weight a u = ((a * D a u * J a u : ℕ) : ℤ) := by
      unfold weight; simp only [Int.natCast_mul]
    rw [hcast] at hbound
    unfold width at hbound
    omega

/-- Only genuine lifts at unchanged critical deficits and seeds in the
finite range are required. This states a reduction, not an asserted lift. -/
theorem all_widths {a u : ℕ} (hu : u+2 < a) (hu₀ : 0 < u)
    (seeds : ∀ b, a ≤ b → b ≤ seedCap a u → Seed a b u → SpanAt a b (b+u))
    (lift : ∀ b, a ≤ b → expected a (b+2) (b+2+u) = expected a b (b+u)+a →
      SpanAt a b (b+u) → ComplexSpan a (b+2) (b+2+u) (expected a b (b+u)+a))
    (b : ℕ) (hab : a ≤ b) : SpanAt a b (b+u) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hs : Seed a b u
    · exact seeds b hab (seed_bound hs hu hu₀ hab) hs
    have hb : a+2 ≤ b := le_of_not_gt (fun h => hs (Or.inl h))
    have he : b-2+2 = b := by omega
    have heq : expected a (b-2+2) (b-2+2+u) = expected a (b-2) (b-2+u)+a := by
      apply (step_le a (b-2) u hu).eq_of_not_lt
      intro hj
      have h := (jump_iff a (b-2) u hu).1 hj
      rw [he] at h
      exact hs (Or.inr h)
    have prev := ih (b-2) (by omega) (by omega)
    have hout := lift (b-2) (by omega) heq prev
    rw [he] at hout heq
    unfold SpanAt
    rw [heq]
    exact hout

#print axioms jump_iff
#print axioms terminal_step
#print axioms seed_bound
#print axioms all_widths

end RectangularH3.ShortPlateau
