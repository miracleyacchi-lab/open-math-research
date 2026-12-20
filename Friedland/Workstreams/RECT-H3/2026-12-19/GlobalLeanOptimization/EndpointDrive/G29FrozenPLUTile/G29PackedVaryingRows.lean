import G29PackedPaddedTile
namespace RectangularH3.Packet.G29Packed
open scoped BigOperators

/-- If adjacent physical rows have different Y points, compress each row
separately before joining them into one fixed-radix tile. -/
theorem packRows_row_scale (B : Nat) {m n : Nat}
    (x : Fin m → Nat) (y : Fin m → Fin n → Nat) :
    packRows B (fun i j => x i*y i j) =
      pack (B^n) (List.ofFn fun i => x i*pack B (List.ofFn (y i))) := by
  unfold packRows
  congr 1
  apply congrArg List.ofFn
  funext i
  simpa only [List.map_ofFn, Function.comp_def] using (pack_map_mul B (x i) (List.ofFn (y i)))

#print axioms packRows_row_scale
end RectangularH3.Packet.G29Packed
