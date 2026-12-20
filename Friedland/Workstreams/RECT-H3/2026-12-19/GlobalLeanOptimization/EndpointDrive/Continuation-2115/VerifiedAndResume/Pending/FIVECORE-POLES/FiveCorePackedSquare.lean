import G29PackedProductRow
import G29KrylovPackedPolynomial
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace RectangularH3.FiveCorePoles
open RectangularH3.Packet.G29Packed Matrix
open scoped BigOperators

abbrev radix : ℕ := 2^32

/-- Check a full modular inverse on the actual selected integer minor.
No proof expands the full square product entry by entry. -/
theorem exact_inverse_of_packed_rows {n : ℕ} (hn : n ≤ 42)
    (A B : Matrix (Fin n) (Fin n) (ZMod 1009))
    (rows : Fin n → ℕ) (carry : Fin n → Fin n → ℕ)
    (hrows : ∀ i, pack radix (List.ofFn (fun j => (A i j).val)) = rows i)
    (hfit : ∀ i j, (if i=j then 1 else 0) + 1009 * carry i j < radix)
    (hid : ∀ i, (∑ k : Fin n, (B i k).val * rows k) =
      radix^i.val + 1009 * pack radix (List.ofFn (carry i))) :
    B * A = 1 := by
  ext i j
  have raw (k : Fin n) : (∑ l : Fin n, (B i l).val * (A l k).val) < radix := by
    calc
      _ ≤ ∑ _ : Fin n, 1008*1008 :=
        Finset.sum_le_sum (fun l _ => Nat.mul_le_mul (by have := (B i l).val_lt; omega)
                                                     (by have := (A l k).val_lt; omega))
      _ = n*(1008*1008) := by simp
      _ < radix := by
        have h := Nat.mul_le_mul_right (1008*1008) hn
        change n * (1008*1008) < 4294967296
        omega
  let e : Fin n → ℕ := fun k => if i=k then 1 else 0
  have eh : pack radix (List.ofFn e) = radix^i.val := by
    rw [RectangularH3.Krylov.pack_ofFn_power_sum]
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro k _ h
      simp [e,h.symm]
    · simp
  have hh := zmod_product_row_of_exact_pack (p:=1009) (by decide : 0 < radix)
    (fun k => (B i k).val) (fun k l => (A k l).val) e (carry i)
    raw (fun k => by by_cases h : i=k <;> simp [e,h]) (hfit i) (by
      simp only [hrows,eh]
      exact hid i) j
  simpa only [ZMod.natCast_zmod_val, Matrix.mul_apply, Matrix.one_apply_ite, e, Nat.cast_ite,
    Nat.cast_zero, Nat.cast_one] using hh

#print axioms exact_inverse_of_packed_rows
end RectangularH3.FiveCorePoles
