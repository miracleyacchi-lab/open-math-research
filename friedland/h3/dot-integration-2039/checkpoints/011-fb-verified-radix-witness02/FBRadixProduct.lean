import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin

/- Exact radix checking for modular inverses, intended to avoid cubic
   kernel reduction. Source-only candidate until strict/K. -/

namespace RectangularH3.FBOriginalV24

open Matrix
open scoped BigOperators

def packNat (B : ℕ) {n : ℕ} (v : Fin n → ℕ) : ℕ :=
  ∑ i, v i * B ^ i.val

theorem packNat_succ (B : ℕ) {n : ℕ} (v : Fin (n+1) → ℕ) :
    packNat B v = v 0 + B * packNat B (fun i : Fin n => v i.succ) := by
  unfold packNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ac_rfl

theorem packNat_inj {B : ℕ} (pos : 0 < B) {n : ℕ} (v w : Fin n → ℕ)
    (hv : ∀ i, v i < B) (hw : ∀ i, w i < B)
    (eq : packNat B v = packNat B w) : v = w := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [packNat_succ, packNat_succ] at eq
    have h0 : v 0 = w 0 := by
      have head (x y : ℕ) (hx : x < B) : (x + B*y) % B = x := by
        rw [Nat.add_mod]
        have hprod : (B*y) % B = 0 := by
          rw [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
        rw [hprod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hx]
      calc
        v 0 = (v 0 + B * packNat B (fun i : Fin n => v i.succ)) % B :=
          (head _ _ (hv 0)).symm
        _ = (w 0 + B * packNat B (fun i : Fin n => w i.succ)) % B :=
          congrArg (fun x : ℕ => x % B) eq
        _ = w 0 := head _ _ (hw 0)
    rw [h0] at eq
    have htail : packNat B (fun i : Fin n => v i.succ) =
        packNat B (fun i : Fin n => w i.succ) := by
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
    have h := ih (fun i : Fin n => v i.succ) (fun i : Fin n => w i.succ)
      (fun i => hv i.succ) (fun i => hw i.succ) htail
    funext i
    refine Fin.cases h0 (fun j => congrFun h j) i

theorem packNat_dot (B : ℕ) {m n : ℕ} (a : Fin m → ℕ)
    (C : Fin m → Fin n → ℕ) :
    packNat B (fun j => ∑ k, a k * C k j) =
      ∑ k, a k * packNat B (C k) := by
  unfold packNat
  calc
    (∑ j, (∑ k, a k * C k j) * B ^ j.val) =
        ∑ j, ∑ k, a k * C k j * B ^ j.val := by
          simp only [Finset.sum_mul]
    _ = ∑ k, ∑ j, a k * C k j * B ^ j.val := Finset.sum_comm
    _ = ∑ k, a k * (∑ j, C k j * B ^ j.val) := by
          simp only [Finset.mul_sum, Nat.mul_assoc]

/-- If all matrix entries of the product fit one radix digit, checking
    packed row identities gives exact integer product identities. Packed
    row vectors PB and PD are supplied separately, so their evaluation
    may be proved once: no repeated packing in every row test. -/
theorem radix_product {n : ℕ} (B capA capC : ℕ)
    (A C D : Fin n → Fin n → ℕ)
    (PB PD : Fin n → ℕ)
    (pos : 0 < B) (hcap : n*capA*capC < B)
    (ha : ∀ i j, A i j ≤ capA) (hc : ∀ i j, C i j ≤ capC)
    (hd : ∀ i j, D i j < B)
    (bpack : ∀ k, PB k = packNat B (C k))
    (dpack : ∀ i, PD i = packNat B (D i))
    (test : ∀ i, (∑ k, A i k * PB k) = PD i) :
    ∀ i j, (∑ k, A i k * C k j) = D i j := by
  intro i j
  have lim (u : Fin n) : (∑ k, A i k * C k u) < B := by
    calc
      (∑ k, A i k * C k u) ≤ ∑ _k : Fin n, capA*capC := by
        apply Finset.sum_le_sum
        intro k _
        exact Nat.mul_le_mul (ha i k) (hc k u)
      _ = n*capA*capC := by simp [Nat.mul_assoc]
      _ < B := hcap
  have check : packNat B (fun u => ∑ k, A i k * C k u) =
      packNat B (D i) := by
    rw [packNat_dot, ← dpack i, ← test i]
    apply Finset.sum_congr rfl
    intro k _
    rw [bpack k]
  exact congrFun (packNat_inj pos _ _ lim (hd i) check) j

def natZMatrix (p : ℕ) {n : ℕ} (A : Fin n → Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (ZMod p) := fun i j => A i j

/-- Verification of integer D=I+pQ via radix products implies the modular
    right-inverse equation. No determinant reduction is involved. -/
theorem radix_modular_inverse {n p : ℕ} (B capA capC : ℕ)
    (A C Q : Fin n → Fin n → ℕ) (PB PD : Fin n → ℕ)
    (pos : 0 < B) (hcap : n*capA*capC < B)
    (ha : ∀ i j, A i j ≤ capA) (hc : ∀ i j, C i j ≤ capC)
    (hd : ∀ i j, p*Q i j + (if i=j then 1 else 0) < B)
    (bpack : ∀ k, PB k = packNat B (C k))
    (dpack : ∀ i, PD i = packNat B (fun j => p*Q i j + (if i=j then 1 else 0)))
    (test : ∀ i, (∑ k, A i k * PB k) = PD i) :
    natZMatrix p A * natZMatrix p C = (1 : Matrix (Fin n) (Fin n) (ZMod p)) := by
  have proof := radix_product B capA capC A C
    (fun i j => p * Q i j + if i=j then 1 else 0)
    PB PD pos hcap ha hc hd bpack dpack test
  let A' : Matrix (Fin n) (Fin n) (ZMod p) := fun i j => A i j
  let C' : Matrix (Fin n) (Fin n) (ZMod p) := fun i j => C i j
  change A' * C' = 1
  ext i j
  calc
    (A' * C') i j = ∑ k, A' i k * C' k j := Matrix.mul_apply
    _ = (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j := by
      have val := congrArg (fun v : ℕ => (v : ZMod p)) (proof i j)
      change (∑ k, (A i k : ZMod p) * (C k j : ZMod p)) = _
      by_cases e : i=j
      · subst j
        simpa [Matrix.one_apply] using val
      · simpa [Matrix.one_apply, e] using val

def radixDigit (B z : ℕ) {n : ℕ} (j : Fin n) : ℕ :=
  (z / B ^ j.val) % B

/-- A bounded packed integer is recovered exactly by reading its digits. -/
theorem packNat_digits {B : ℕ} (pos : 0 < B) {n : ℕ} (z : ℕ)
    (hz : z < B ^ n) : packNat B (radixDigit B z : Fin n → ℕ) = z := by
  induction n generalizing z with
  | zero =>
    have zz : z = 0 := Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (show z < 0+1 by simpa using hz))
    simp [packNat, zz]
  | succ n ih =>
    rw [packNat_succ]
    have htail : z / B < B ^ n :=
      (Nat.div_lt_iff_lt_mul pos).mpr (by simpa only [pow_succ] using hz)
    have digit_eq : (fun i : Fin n => radixDigit B z i.succ) =
        (radixDigit B (z/B) : Fin n → ℕ) := by
      funext i
      unfold radixDigit
      rw [Fin.val_succ, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm B]
    rw [digit_eq, ih _ htail]
    simpa [radixDigit] using Nat.mod_add_div z B

/-- Checked direct radix row encodings: matrix C and integer target D
    are the respective digits of PB and PD. No recomputation of all
    packed row values required in each product row. -/
theorem radix_inverse_digits {n p : ℕ} (B capA capC : ℕ)
    (A : Fin n → Fin n → ℕ) (PB PD : Fin n → ℕ)
    (pos : 0 < B) (hcap : n*capA*capC < B)
    (ha : ∀ i j, A i j ≤ capA)
    (hc : ∀ k j : Fin n, radixDigit B (PB k) j ≤ capC)
    (hb : ∀ k, PB k < B^n) (hd : ∀ i, PD i < B^n)
    (modok : ∀ i j, radixDigit B (PD i) j % p = (if i=j then 1 else 0))
    (test : ∀ i, (∑ k, A i k * PB k) = PD i) :
    natZMatrix p A * natZMatrix p (fun i j : Fin n => radixDigit B (PB i) j) =
      (1 : Matrix (Fin n) (Fin n) (ZMod p)) := by
  let C : Fin n → Fin n → ℕ := fun i j => radixDigit B (PB i) j
  let D : Fin n → Fin n → ℕ := fun i j => radixDigit B (PD i) j
  let Q : Fin n → Fin n → ℕ := fun i j => D i j / p
  have deq (i j : Fin n) : p * Q i j + (if i=j then 1 else 0) = D i j := by
    rw [← modok i j]
    rw [Nat.add_comm]
    exact Nat.mod_add_div (D i j) p
  apply radix_modular_inverse (p:=p) B capA capC A C Q PB PD pos hcap ha hc
  · intro i j
    rw [deq]
    exact Nat.mod_lt _ pos
  · intro k
    exact (packNat_digits pos _ (hb k)).symm
  · intro i
    have e : (fun j => p * Q i j + if i=j then 1 else 0) = D i := funext (deq i)
    rw [e]
    exact (packNat_digits pos _ (hd i)).symm
  exact test

#print axioms packNat_inj
#print axioms radix_product
#print axioms radix_modular_inverse
#print axioms packNat_digits
#print axioms radix_inverse_digits

end RectangularH3.FBOriginalV24
