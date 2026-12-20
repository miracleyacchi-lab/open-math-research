import G29PackedProductRow
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace RectangularH3.FiveCorePoles
open RectangularH3.Packet.G29Packed Matrix
open scoped BigOperators

theorem integer_annihilation_of_offset_pack {I J : Type*} [Fintype J] {n : ℕ}
    (A : Matrix I J ℤ) (F : Matrix (Fin n) J ℤ)
    (l : I → J → ℕ) (u : J → Fin n → ℕ) (offset B : ℕ) (hB : 0 < B)
    (hl : ∀ i j, (l i j : ℤ) = A i j)
    (hu : ∀ j k, (u j k : ℤ) = F k j + (offset : ℤ))
    (packed : J → ℕ)
    (hp : ∀ j, pack B (List.ofFn (u j)) = packed j)
    (hraw : ∀ i k, (∑ j : J, l i j * u j k) < B)
    (hfit : ∀ i, offset * (∑ j : J, l i j) < B)
    (hpack : ∀ i, (∑ j : J, l i j * packed j) =
      pack B (List.ofFn (fun _ : Fin n => offset * ∑ j : J, l i j))) :
    A * F.transpose = 0 := by
  ext i k
  have hi := hpack i
  simp only [← hp] at hi
  rw [← pack_ofFn_weighted_sum] at hi
  have h := (pack_ofFn_eq_iff hB _ _ (hraw i) (fun _ => hfit i)).mp hi
  have hk := congrFun h k
  have hZ := congrArg (fun z : ℕ => (z : ℤ)) hk
  simp only [Nat.cast_sum, Nat.cast_mul, hl, hu, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul] at hZ
  change (∑ j : J, A i j * F k j) = 0
  linarith only [hZ, show ∑ j : J, A i j * (offset : ℤ) =
      (offset : ℤ) * ∑ j : J, A i j by
        rw [← Finset.sum_mul, mul_comm]]

#print axioms integer_annihilation_of_offset_pack
end RectangularH3.FiveCorePoles
