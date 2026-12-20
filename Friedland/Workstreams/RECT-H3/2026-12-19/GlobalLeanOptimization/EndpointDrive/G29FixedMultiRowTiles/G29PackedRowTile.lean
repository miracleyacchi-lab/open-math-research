import G29PackedVaryingRows
namespace RectangularH3.Packet.G29Packed
open scoped BigOperators

/-- A multiple-of-p padding lets the right side use raw outer products
rather than individually reducing physical matrix entries. -/
theorem zmod_matrix_tile_of_padded_rows {I : Type*} [Fintype I]
    {B p m n d : Nat} (hB : 0 < B)
    (l : Fin m → I → Nat) (u : I → Fin n → Nat)
    (x : Fin m → Nat) (y : Fin m → Fin n → Nat) (c : Fin m → Fin n → Nat)
    (hraw : ∀ i j, (∑ k, l i k * u k j) + p*d < B)
    (hfit : ∀ i j, x i*y i j + p*c i j < B)
    (hpack : (∑ k, pack (B^n) (List.ofFn fun i => l i k) * pack B (List.ofFn (u k))) +
       p*packRows B (fun _ : Fin m => fun _ : Fin n => d) =
       pack (B^n) (List.ofFn fun i => x i*pack B (List.ofFn (y i))) + p*packRows B c) :
    ∀ i j, (∑ k, (l i k : ZMod p)*(u k j : ZMod p)) = (x i : ZMod p)*(y i j : ZMod p) := by
  rw [← packRows_product, ← packRows_affine, ← packRows_row_scale, ← packRows_affine] at hpack
  have hc : (fun i : Fin m => pack B (List.ofFn fun j => (∑ k, l i k*u k j)+p*d)) =
      fun i => pack B (List.ofFn fun j => x i*y i j+p*c i j) := by
    apply (pack_ofFn_eq_iff (pow_pos hB n) _ _ _ _).mp hpack
    all_goals
      intro i
      simpa only [List.length_ofFn] using
        (pack_lt_pow (B := B) (xs := List.ofFn _) (by
          intro a ha
          obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
          first | exact hraw i j | exact hfit i j))
  intro i j
  have hd := congrFun ((pack_ofFn_eq_iff hB _ _ (hraw i) (hfit i)).mp (congrFun hc i)) j
  have he := congrArg (fun a : Nat => (a : ZMod p)) hd
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, ZMod.natCast_self,
    zero_mul, add_zero] using he

#print axioms zmod_matrix_tile_of_padded_rows
end RectangularH3.Packet.G29Packed
