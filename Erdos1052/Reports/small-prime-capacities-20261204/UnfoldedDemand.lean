import Std

namespace Erdos1052.UnfoldedDemand

def factorProduct : List (Nat × Nat) → Nat
  | [] => 1
  | (q, _) :: tail => q * factorProduct tail

def totalDemand : List (Nat × Nat) → Nat
  | [] => 0
  | (_, d) :: tail => d + totalDemand tail

def valid : List (Nat × Nat) → Prop
  | [] => True
  | (q, d) :: tail => 6 ^ d < q ∧ valid tail

theorem productBound (xs : List (Nat × Nat)) (h : valid xs) :
    6 ^ totalDemand xs ≤ factorProduct xs := by
  induction xs with
  | nil => decide
  | cons r tail ih =>
    obtain ⟨q,d⟩ := r
    obtain ⟨hd, ht⟩ := h
    simp only [totalDemand, factorProduct, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt hd) (ih ht)

theorem nonemptyProductBound (q d : Nat) (tail : List (Nat × Nat))
    (h : valid ((q,d)::tail)) :
    6 ^ totalDemand ((q,d)::tail) < factorProduct ((q,d)::tail) := by
  obtain ⟨hd,ht⟩ := h
  simp only [totalDemand, factorProduct, Nat.pow_add]
  have hp : 0 < 6 ^ totalDemand tail := Nat.pow_pos (by decide)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd hp)
    (Nat.mul_le_mul_left q (productBound tail ht))

/-- The integer induction step with every large child listed with its
    multiplicity. The remaining factors include 2, and also 3 at a marked row. -/
theorem primeRow (p : Nat) (marked : Bool) (xs : List (Nat × Nat))
    (large : 7 ≤ p) (ok : valid xs)
    (cost : (if marked then 6 else 2) * factorProduct xs ≤ p + 1) :
    6 ^ ((if marked then 1 else 0) + totalDemand xs) < p := by
  cases xs with
  | nil =>
    cases marked <;> simp [totalDemand] <;> omega
  | cons r tail =>
    obtain ⟨q,d⟩ := r
    have smaller := nonemptyProductBound q d tail ok
    cases marked with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at *
      omega
    | true =>
      simp only [↓reduceIte] at *
      rw [Nat.pow_add, Nat.pow_one]
      omega

#print axioms primeRow
end Erdos1052.UnfoldedDemand
