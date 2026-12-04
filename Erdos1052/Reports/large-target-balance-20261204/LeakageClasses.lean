import Std

namespace Erdos1052.LeakageClasses

/-- The residue used to remove undesirable targets, at arbitrary exponents. -/
theorem class_one_row (p t m : Nat) (hm : 2 < m) (hp : p % m = 1) :
    (p^t+1) % m = 2 := by
  rw [Nat.add_mod, Nat.pow_mod, hp, Nat.one_pow]
  have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % m = 2 := Nat.mod_eq_of_lt hm
  simpa [h1] using h2

theorem target_excluded (p t m : Nat) (hm : 2 < m) (hp : p % m = 1) :
    ¬ m ∣ p^t+1 := by
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  have hn := class_one_row p t m hm hp
  omega

/-- An arbitrary row satisfying the dyadic CRT class contributes one copy of 2. -/
theorem minimum_dyadic_row (p t : Nat) (hp : p % 4 = 1) :
    2 ∣ p^t+1 ∧ ¬ 4 ∣ p^t+1 := by
  have h := class_one_row p t 4 (by decide) hp
  constructor
  · apply Nat.dvd_of_mod_eq_zero
    omega
  · exact target_excluded p t 4 (by decide) hp

#print axioms class_one_row
#print axioms target_excluded
#print axioms minimum_dyadic_row

end Erdos1052.LeakageClasses
