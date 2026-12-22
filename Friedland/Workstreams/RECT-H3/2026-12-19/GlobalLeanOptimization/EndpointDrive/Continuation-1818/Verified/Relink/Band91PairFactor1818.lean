import Band91InitialArmPacked1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

private theorem packed_append1818 (B : Nat) (xs ys : List Nat) :
    pack B (xs ++ ys) = pack B xs + B^xs.length * pack B ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, pack_cons, List.length_cons, ih, pow_succ]
    ring

private theorem packed_tensor_lists1818 (B : Nat) (xs ys : List Nat) :
    pack B (List.flatten (xs.map (fun x => ys.map (fun y => x*y)))) =
      pack (B^ys.length) xs * pack B ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, packed_append1818, List.length_map,
      pack_map_mul, ih, pack_cons]
    ring

/-- The unreduced PHYSICAL pair row factors as two thirteen-letter words.
With a carry-safe radix, the coefficients of this integer word are exactly
those needed by the modular normalized product. -/
theorem pack_pair91_physical_factor1818 (B : Nat) (t : Fin 134) :
    pack B (List.ofFn (fun v : Fin (13*13) =>
      armCoordXN1818 t ⟨v.val/13,by have := v.isLt; omega⟩ *
      armCoordYN1818 t ⟨v.val%13,Nat.mod_lt _ (by decide)⟩)) =
      pack (B^13) (List.ofFn (armCoordXN1818 t)) *
      pack B (List.ofFn (armCoordYN1818 t)) := by
  conv_lhs => rw [List.ofFn_mul (m:=13) (n:=13)]
  have h : ∀ (i j : Fin 13),
      (i.val*13+j.val)/13 = i.val ∧ (i.val*13+j.val)%13 = j.val := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hd (i j : Fin 13) : (i.val*13+j.val)/13 = i.val := (h i j).1
  have hm (i j : Fin 13) : (i.val*13+j.val)%13 = j.val := (h i j).2
  simp only [hd,hm,Fin.eta]
  have h' := packed_tensor_lists1818 B (List.ofFn (armCoordXN1818 t))
    (List.ofFn (armCoordYN1818 t))
  simpa only [List.map_ofFn, Function.comp_def, List.length_ofFn] using h' 

set_option maxRecDepth 16000 in
theorem pair91_raw_pack_first1818 :
    pack (2^38) (List.ofFn (fun v : Fin (13*13) =>
      armCoordXN1818 0 ⟨v.val/13,by have := v.isLt; omega⟩ *
      armCoordYN1818 0 ⟨v.val%13,Nat.mod_lt _ (by decide)⟩)) =
      pack ((2^38)^13) (List.ofFn (armCoordXN1818 (0 : Fin 134))) *
      pack (2^38) (List.ofFn (armCoordYN1818 (0 : Fin 134))) :=
  pack_pair91_physical_factor1818 (2^38) 0

#print axioms pack_pair91_physical_factor1818
#print axioms pair91_raw_pack_first1818
end RectangularH3.LowDeficit.BAND
