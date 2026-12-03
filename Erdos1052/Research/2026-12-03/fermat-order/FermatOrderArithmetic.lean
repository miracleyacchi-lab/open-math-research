import Mathlib

/-! Elementary arithmetic lemmas for the Fermat-order multiplicity argument.
This is a standalone candidate, not a proof of the original H2. The charge budget
and the forced-leaf implication are inputs from the separate mathematical proof.
No Lean executable was available at authoring time. -/

namespace Erdos1052FermatOrder

/-- A sequence of positive multiples cannot contain more than C charged indices. -/
theorem multiples_cap (m C h : ℕ)
    (hbudget : ∀ l : ℕ, 0 < l → l * h < m → l ≤ C) :
    m ≤ (C + 1) * h := by
  by_contra hn
  have hlt : (C + 1) * h < m := by omega
  have hb := hbudget (C + 1) (by omega) hlt
  omega

/-- If a first hit occurs at j0, every C+1 consecutive hits would exceed C. -/
theorem shifted_cap (m C h j0 : ℕ)
    (hbudget : ∀ l : ℕ, j0 + l * h < m → l < C) :
    m ≤ j0 + C * h := by
  by_contra hn
  have hlt : j0 + C * h < m := by omega
  have hb := hbudget C hlt
  omega

/-- An integer larger than a proper divisor greater than 1 is not prime. -/
theorem composite_of_proper_factor (n r : ℕ) (hr : 1 < r)
    (hsmall : r < n) (hdvd : r ∣ n) : ¬ n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · omega
  · omega

/-- Passing from the residual charge C to the whole charge X. -/
theorem charge_cap (m C X T L : ℕ)
    (hT : 2 ≤ T) (hsum : X = C + T)
    (hm : m ≤ (C + 1) * L) : m ≤ (X - 1) * L := by
  have h : C + 1 ≤ X - 1 := by omega
  exact hm.trans (Nat.mul_le_mul_right L h)

/-- A q=2 mod 3 odd-index progression gives the elementary half-density bound. -/
theorem odd_indices_cap (m C : ℕ)
    (hbudget : ∀ l : ℕ, 2*l+1 < m → l < C) : m ≤ 2*C+1 := by
  by_contra hn
  have hh : 2*C+1 < m := by omega
  have hb := hbudget C hh
  omega

/-- The maximum over chosen moduli controls all individual periods. -/
theorem threshold_contradiction (m C h L : ℕ)
    (hh : h ≤ L) (hm : (C + 1)*L < m)
    (hcap : m ≤ (C + 1)*h) : False := by
  have hle := Nat.mul_le_mul_left (C+1) hh
  omega

/-- The final CRT lower-bound step; the residue-class certificate is separate. -/
theorem crt_lower_bound (q l : ℕ)
    (hl : 20 ≤ l) (hq : q = 1 + 2*4294967295*l) :
    171798691801 ≤ q := by omega

#print axioms multiples_cap
#print axioms shifted_cap
#print axioms composite_of_proper_factor
#print axioms charge_cap
#print axioms odd_indices_cap
#print axioms threshold_contradiction
#print axioms crt_lower_bound

end Erdos1052FermatOrder
