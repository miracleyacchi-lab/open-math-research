import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Basic

namespace RectangularH3.CyclicMultiRoots24

private theorem primeOfFin (P B : ℕ) (hP : 2 ≤ P) (hB : Nat.sqrt P < B)
    (h : ∀ d : Fin B, 2 ≤ d.val → ¬ d.val ∣ P) : Nat.Prime P :=
  Nat.prime_def_le_sqrt.mpr
    ⟨hP, fun d h₂ hle => h ⟨d, lt_of_le_of_lt hle hB⟩ h₂⟩

theorem prime547 : Fact (Nat.Prime 547) :=
  ⟨primeOfFin 547 24 (by decide) (Nat.sqrt_lt.mpr (by decide)) (by decide)⟩
theorem prime1123 : Fact (Nat.Prime 1123) :=
  ⟨primeOfFin 1123 34 (by decide) (Nat.sqrt_lt.mpr (by decide)) (by decide)⟩
theorem prime241 : Fact (Nat.Prime 241) :=
  ⟨primeOfFin 241 16 (by decide) (Nat.sqrt_lt.mpr (by decide)) (by decide)⟩

private theorem powers_inj {F : Type*} [CommGroupWithZero F] {n : ℕ}
    {r : F} (hr : r ≠ 0) (h : ∀ d : Fin n, d.val ≠ 0 → r ^ d.val ≠ 1) :
    Function.Injective (fun d : Fin n => r ^ d.val) := by
  intro i j heq
  have impossible (I J : Fin n) (hlt : I.val < J.val)
      (he : r ^ I.val = r ^ J.val) : False := by
    let d : Fin n := ⟨J.val-I.val, (Nat.sub_le _ _).trans_lt J.isLt⟩
    have hm : r ^ I.val * r ^ d.val = r ^ I.val * 1 := by
      change r ^ I.val * r ^ (J.val-I.val) = r ^ I.val * 1
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, he]
    exact h d (Nat.ne_of_gt (Nat.sub_pos_of_lt hlt))
      (mul_left_cancel₀ (pow_ne_zero _ hr) hm)
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · exact (impossible i j hlt heq).elim
  · exact Fin.ext he
  · exact (impossible j i hgt heq.symm).elim

theorem root547_7_ne : (9 : ZMod 547) ≠ 0 := by decide
theorem root547_7_pow : (9 : ZMod 547) ^ 7 = 1 := by decide
theorem root547_7_inj : Function.Injective (fun i : Fin 7 => (9 : ZMod 547) ^ i.val) := by
  let := prime547
  exact powers_inj root547_7_ne (by decide)

theorem root547_13_ne : (46 : ZMod 547) ≠ 0 := by decide
theorem root547_13_pow : (46 : ZMod 547) ^ 13 = 1 := by decide
theorem root547_13_inj : Function.Injective (fun i : Fin 13 => (46 : ZMod 547) ^ i.val) := by
  let := prime547
  exact powers_inj root547_13_ne (by decide)

theorem root1123_17_ne : (6 : ZMod 1123) ≠ 0 := by decide
theorem root1123_17_pow : (6 : ZMod 1123) ^ 17 = 1 := by decide
theorem root1123_17_inj : Function.Injective (fun i : Fin 17 => (6 : ZMod 1123) ^ i.val) := by
  let := prime1123
  exact powers_inj root1123_17_ne (by decide)

theorem root1123_11_ne : (7 : ZMod 1123) ≠ 0 := by decide
theorem root1123_11_pow : (7 : ZMod 1123) ^ 11 = 1 := by decide
theorem root1123_11_inj : Function.Injective (fun i : Fin 11 => (7 : ZMod 1123) ^ i.val) := by
  let := prime1123
  exact powers_inj root1123_11_ne (by decide)

theorem root241_10_ne : (36 : ZMod 241) ≠ 0 := by decide
theorem root241_10_pow : (36 : ZMod 241) ^ 10 = 1 := by decide
theorem root241_10_inj : Function.Injective (fun i : Fin 10 => (36 : ZMod 241) ^ i.val) := by
  let := prime241
  exact powers_inj root241_10_ne (by decide)

theorem root241_24_ne : (2 : ZMod 241) ≠ 0 := by decide
theorem root241_24_pow : (2 : ZMod 241) ^ 24 = 1 := by decide
theorem root241_24_inj : Function.Injective (fun i : Fin 24 => (2 : ZMod 241) ^ i.val) := by
  let := prime241
  exact powers_inj root241_24_ne (by decide)

#print axioms prime1123
#print axioms root241_24_inj

end RectangularH3.CyclicMultiRoots24

