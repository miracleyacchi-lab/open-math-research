import G29PackedDigits
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RectangularH3.Packet.G29Packed
open scoped BigOperators

theorem pack_ofFn_sum {I : Type*} [Fintype I] (B : Nat) {n : Nat}
    (f : I → Fin n → Nat) :
    pack B (List.ofFn fun k => ∑ i : I, f i k) =
      ∑ i : I, pack B (List.ofFn (f i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,pack_cons]
    rw [ih (fun i k => f i k.succ),Finset.sum_add_distrib,Finset.mul_sum]

theorem pack_ofFn_weighted_sum {I : Type*} [Fintype I] (B : Nat) {n : Nat}
    (l : I → Nat) (u : I → Fin n → Nat) :
    pack B (List.ofFn fun k => ∑ i : I, l i * u i k) =
      ∑ i : I, l i * pack B (List.ofFn (u i)) := by
  rw [pack_ofFn_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh := pack_map_mul B (l i) (List.ofFn (u i))
  rw [List.map_ofFn] at hh
  exact hh

private theorem zipWith_ofFn_same {n : Nat} (f : Nat → Nat → Nat)
    (x y : Fin n → Nat) :
    List.zipWith f (List.ofFn x) (List.ofFn y) =
      List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ,List.zipWith_cons_cons,ih]

/-- A packed natural product certificate expressed on the *actual* factors.
It certifies all the entries of this strip in the modular row product. -/
theorem zmod_product_row_of_exact_pack {I : Type*} [Fintype I] {B p n : Nat}
    (hB : 0 < B) (l : I → Nat) (u : I → Fin n → Nat)
    (r c : Fin n → Nat)
    (hraw : ∀ k, (∑ i : I, l i * u i k) < B)
    (hres : ∀ k, r k < p)
    (hfit : ∀ k, r k + p * c k < B)
    (hpack : (∑ i : I, l i * pack B (List.ofFn (u i))) =
      pack B (List.ofFn r) + p * pack B (List.ofFn c)) :
    ∀ k, (∑ i : I, (l i : ZMod p) * (u i k : ZMod p)) = (r k : ZMod p) := by
  rw [← pack_ofFn_weighted_sum] at hpack
  have hsum :
      (fun k : Fin n => (∑ i : I, l i * u i k) % p) = r := by
    apply List.ofFn_injective
    change List.ofFn ((fun x : Nat => x % p) ∘ (fun k : Fin n => ∑ i : I, l i * u i k)) = List.ofFn r
    rw [← List.map_ofFn]
    apply map_mod_of_pack_affine hB (qs := List.ofFn c)
    · simp
    · simp
    · simpa using hraw
    · simpa using hres
    · rw [zipWith_ofFn_same]
      simpa using hfit
    · exact hpack
  intro k
  have hk := congrFun hsum k
  rw [← hk,ZMod.natCast_mod]
  simp only [Nat.cast_sum,Nat.cast_mul]

#print axioms zmod_product_row_of_exact_pack
end RectangularH3.Packet.G29Packed
