import FBRadixProduct
open scoped BigOperators
namespace RectangularH3.FBOriginalV24

/-- Rectangular packed product, direct digit encodings of the right factor
    and the checked product. The summation length, not output dimensions,
    bounds carries. -/
theorem radix_rect_product_digits {m k n : ℕ} (B capA capC : ℕ)
    (A : Fin m → Fin k → ℕ) (PB : Fin k → ℕ) (PD : Fin m → ℕ)
    (pos : 0 < B) (hcap : k*capA*capC < B)
    (ha : ∀ i j, A i j ≤ capA)
    (hc : ∀ t : Fin k, ∀ j : Fin n, radixDigit B (PB t) j ≤ capC)
    (hb : ∀ t, PB t < B^n) (hd : ∀ i, PD i < B^n)
    (test : ∀ i, (∑ t, A i t * PB t) = PD i) :
    ∀ i : Fin m, ∀ j : Fin n,
      (∑ t, A i t * radixDigit B (PB t) j) = radixDigit B (PD i) j := by
  intro i j
  let C : Fin k → Fin n → ℕ := fun t u => radixDigit B (PB t) u
  let D : Fin m → Fin n → ℕ := fun i u => radixDigit B (PD i) u
  have lim (u : Fin n) : (∑ t, A i t * C t u) < B := by
    calc
      (∑ t, A i t * C t u) ≤ ∑ _t : Fin k, capA*capC := by
        apply Finset.sum_le_sum
        intro t _
        exact Nat.mul_le_mul (ha i t) (hc t u)
      _ = k*capA*capC := by simp [Nat.mul_assoc]
      _ < B := hcap
  have check : packNat B (fun u => ∑ t, A i t * C t u) =
      packNat B (D i) := by
    rw [packNat_dot]
    have h1 (t : Fin k) : packNat B (C t) = PB t :=
      packNat_digits pos _ (hb t)
    have h2 : packNat B (D i) = PD i := packNat_digits pos _ (hd i)
    simp only [h1,h2]
    exact test i
  have hD (u : Fin n) : D i u < B := Nat.mod_lt _ pos
  exact congrFun (packNat_inj pos _ _ lim hD check) j

/-- A directly checked packed rectangular product with each target digit
    divisible by p supplies exact modular annihilation. -/
theorem radix_rect_zero {m k n p : ℕ} (B capA capC : ℕ)
    (A : Fin m → Fin k → ℕ) (PB : Fin k → ℕ) (PD : Fin m → ℕ)
    (pos : 0 < B) (hcap : k*capA*capC < B)
    (ha : ∀ i j, A i j ≤ capA)
    (hc : ∀ t : Fin k, ∀ j : Fin n, radixDigit B (PB t) j ≤ capC)
    (hb : ∀ t, PB t < B^n) (hd : ∀ i, PD i < B^n)
    (test : ∀ i, (∑ t, A i t * PB t) = PD i)
    (zero : ∀ i : Fin m, ∀ j : Fin n, radixDigit B (PD i) j % p = 0) :
    ∀ i : Fin m, ∀ j : Fin n,
      (∑ t, A i t * radixDigit B (PB t) j) % p = 0 := by
  intro i j
  rw [radix_rect_product_digits B capA capC A PB PD pos hcap ha hc hb hd test i j]
  exact zero i j

#print axioms radix_rect_product_digits
#print axioms radix_rect_zero
end RectangularH3.FBOriginalV24
