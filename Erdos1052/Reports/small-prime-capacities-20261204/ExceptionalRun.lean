import Std

namespace Erdos1052.ExceptionalRun

/-- A complete period with residue one reduces the exponent. -/
theorem powPeriod (b d n m : Nat) (hm : 1 < m) (hperiod : b^d % m = 1) :
    b^n % m = b^(n%d) % m := by
  calc
    b^n % m = (b^(n%d) * (b^d)^(n/d)) % m := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div]
    _ = b^(n%d) % m := by
      have h : ((b^d)^(n/d)) % m = 1 := by
        rw [Nat.pow_mod (b^d) (n/d) m, hperiod, Nat.one_pow, Nat.mod_eq_of_lt hm]
      rw [Nat.mul_mod, h, Nat.mul_one, Nat.mod_mod]

/-- At length one the signed condition gives 2^h ≡ 14 (mod 25). -/
theorem firstClass (h : Nat) (sign : 2^h % 25 = 14) : h % 20 = 6 := by
  have hp := powPeriod 2 20 h 25 (by decide) (by decide)
  have table : ∀ a : Fin 20, 2^a.val % 25 = 14 → a.val = 6 := by decide
  exact table ⟨h%20, Nat.mod_lt _ (by decide)⟩ (hp.symm.trans sign)

/-- At length two the signed condition gives 2^h ≡ 6 (mod 25). -/
theorem secondClass (h : Nat) (sign : 2^h % 25 = 6) : h % 20 = 8 := by
  have hp := powPeriod 2 20 h 25 (by decide) (by decide)
  have table : ∀ a : Fin 20, 2^a.val % 25 = 6 → a.val = 8 := by decide
  exact table ⟨h%20, Nat.mod_lt _ (by decide)⟩ (hp.symm.trans sign)

/-- The prospective first terminal then satisfies 5*2^h ≡ 1 (mod 11). -/
theorem firstObstruction (h : Nat) (sign : 2^h % 25 = 14) :
    (5*2^h) % 11 = 1 := by
  rw [Nat.mul_mod, powPeriod 2 20 h 11 (by decide) (by decide), firstClass h sign]

#print axioms powPeriod
#print axioms firstClass
#print axioms secondClass
#print axioms firstObstruction
end Erdos1052.ExceptionalRun
