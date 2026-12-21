import D8CoordBlock0to81522
import D8CoordBlock8to161522
import D8CoordBlock16to241522
import D8CoordBlock24to321522
import D8CoordBlock32to401522
import D8CoordBlock40to481522
import D8CoordBlock48to571522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
open RectangularH3.Packet.G29Packed
theorem covered_rows1522 (P : Fin 57 → Prop)
    (h0 : ∀ i : Fin 8, P (row0to8 i))
    (h8 : ∀ i : Fin 8, P (row8to16 i))
    (h16 : ∀ i : Fin 8, P (row16to24 i))
    (h24 : ∀ i : Fin 8, P (row24to32 i))
    (h32 : ∀ i : Fin 8, P (row32to40 i))
    (h40 : ∀ i : Fin 8, P (row40to48 i))
    (h48 : ∀ i : Fin 9, P (row48to57 i))
    (i : Fin 57) : P i := by
  by_cases hh8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by have := i.isLt; omega⟩
    have hj : row0to8 j = i := Fin.ext (by dsimp [row0to8,j]; omega)
    exact hj ▸ h0 j
  by_cases hh16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by have := i.isLt; omega⟩
    have hj : row8to16 j = i := Fin.ext (by dsimp [row8to16,j]; omega)
    exact hj ▸ h8 j
  by_cases hh24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by have := i.isLt; omega⟩
    have hj : row16to24 j = i := Fin.ext (by dsimp [row16to24,j]; omega)
    exact hj ▸ h16 j
  by_cases hh32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by have := i.isLt; omega⟩
    have hj : row24to32 j = i := Fin.ext (by dsimp [row24to32,j]; omega)
    exact hj ▸ h24 j
  by_cases hh40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by have := i.isLt; omega⟩
    have hj : row32to40 j = i := Fin.ext (by dsimp [row32to40,j]; omega)
    exact hj ▸ h32 j
  by_cases hh48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by have := i.isLt; omega⟩
    have hj : row40to48 j = i := Fin.ext (by dsimp [row40to48,j]; omega)
    exact hj ▸ h40 j
  let j : Fin 9 := ⟨i.val-48, by have := i.isLt; omega⟩
  have hj : row48to57 j = i := Fin.ext (by dsimp [row48to57,j]; omega)
  exact hj ▸ h48 j
attribute [local irreducible] physicalNat word u rhs quo physical
theorem words_all1522 : ∀ i : Fin 57, pack beta (List.ofFn (physicalNat i)) = word i :=
  covered_rows1522 (fun i => pack beta (List.ofFn (physicalNat i)) = word i) words0to8 words8to16 words16to24 words24to32 words32to40 words40to48 words48to57
theorem norm_all1522 (i : Fin 57) (w : Fin 114) :
    (∑ k : Fin 57, (u i k : ZMod 1009) * physical k w) = (rhs i w : ZMod 1009) :=
  norm_handler1522 i words_all1522 (covered_rows1522 (fun j => (∑ k : Fin 57, u j k * word k) =
      pack beta (List.ofFn (rhs j)) + 1009 * pack beta (List.ofFn (quo j)))
    packed0to8 packed8to16 packed16to24 packed24to32 packed32to40 packed40to48 packed48to57 i) w
#print axioms words_all1522
#print axioms norm_all1522

end RectangularH3.D8Coordinate1522
