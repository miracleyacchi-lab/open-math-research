import G29PackedProductRow
import Mathlib.Algebra.BigOperators.Ring.List

namespace RectangularH3.Packet.G29Packed
open scoped BigOperators

def packRows (B : Nat) {m n : Nat} (f : Fin m → Fin n → Nat) : Nat :=
  pack (B^n) (List.ofFn fun i => pack B (List.ofFn (f i)))

/-- Rectangular tile contraction checks one full packed product per inner index,
not one full dot product per output coefficient. -/
theorem packRows_product {I : Type*} [Fintype I] (B : Nat) {m n : Nat}
    (l : Fin m → I → Nat) (u : I → Fin n → Nat) :
    packRows B (fun i j => ∑ k, l i k * u k j) =
    ∑ k, pack (B^n) (List.ofFn fun i => l i k) * pack B (List.ofFn (u k)) := by
  unfold packRows
  simp_rw [pack_ofFn_weighted_sum]
  rw [pack_ofFn_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_comm (l _ k)]
  have h := pack_map_mul (B^n) (pack B (List.ofFn (u k))) (List.ofFn (fun i => l i k))
  rw [List.map_ofFn] at h
  exact h.trans (mul_comm _ _)

private theorem pack_ofFn_affine_g29 (B p : Nat) {n : Nat}
    (r c : Fin n → Nat) :
    pack B (List.ofFn fun i => r i+p*c i) =
      pack B (List.ofFn r) + p*pack B (List.ofFn c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,pack_cons,ih (fun i => r i.succ) (fun i => c i.succ)]
    ring

theorem packRows_affine (B p : Nat) {m n : Nat} (r c : Fin m → Fin n → Nat) :
    packRows B (fun i j => r i j+p*c i j) = packRows B r + p*packRows B c := by
  unfold packRows
  simp_rw [pack_ofFn_affine_g29]

private theorem pack_row_bound {B n : Nat} (f : Fin n → Nat) (h : ∀ i, f i < B) :
    pack B (List.ofFn f) < B^n := by
  simpa only [List.length_ofFn] using
    (pack_lt_pow (B := B) (xs := List.ofFn f) (by
      intro d hd
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
      exact h i))

/-- Recover every entry of a modular matrix tile from a single no-carry
integer identity. All digit bounds are for the actual factors. -/
theorem zmod_matrix_tile_of_exact_pack {I : Type*} [Fintype I] {B p m n : Nat}
    (hB : 0 < B) (l : Fin m → I → Nat) (u : I → Fin n → Nat)
    (r c : Fin m → Fin n → Nat)
    (hraw : ∀ i j, (∑ k, l i k * u k j) < B)
    (hfit : ∀ i j, r i j + p * c i j < B)
    (hpack : (∑ k, pack (B^n) (List.ofFn fun i => l i k) * pack B (List.ofFn (u k))) =
      packRows B r + p * packRows B c) :
    ∀ i j, (∑ k, (l i k : ZMod p) * (u k j : ZMod p)) = (r i j : ZMod p) := by
  rw [← packRows_product, ← packRows_affine] at hpack
  have hrow : (fun i : Fin m => pack B (List.ofFn fun j => ∑ k, l i k * u k j)) =
      fun i => pack B (List.ofFn fun j => r i j + p * c i j) :=
    (pack_ofFn_eq_iff (pow_pos hB n) _ _ (fun i => pack_row_bound _ (hraw i))
      (fun i => pack_row_bound _ (hfit i))).mp hpack
  intro i j
  have hd : (fun j : Fin n => ∑ k, l i k * u k j) = fun j => r i j + p * c i j :=
    (pack_ofFn_eq_iff hB _ _ (hraw i) (hfit i)).mp (congrFun hrow i)
  have hj := congrArg (fun f : Fin n → Nat => (f j : ZMod p)) hd
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, ZMod.natCast_self,
    zero_mul, add_zero] using hj

#print axioms zmod_matrix_tile_of_exact_pack
end RectangularH3.Packet.G29Packed
