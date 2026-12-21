import D8LQTile01353
import D8LQTile11353
import D8LQTile21353
import D8LQTile31353
import D8LQTile41353
import D8LQTile51353
import D8LQTile61353
namespace RectangularH3.LowDeficit.BAND.D8LQ1353
open scoped BigOperators
theorem saved_left_inverse (i k : I) :
    (∑ j : I, (left i j : ZMod 1009) * (C j k : ZMod 1009)) = (if i = k then 1 else 0) := by
  by_cases h0 : i.val < 7
  ·
    let ii : Fin 7 := ⟨i.val-0, by omega⟩
    have he : Tile0.row ii = i := by
      apply Fin.ext
      change 0+(i.val-0) = i.val
      omega
    simpa only [he] using Tile0.entry_identity ii k
  by_cases h1 : i.val < 14
  ·
    let ii : Fin 7 := ⟨i.val-7, by omega⟩
    have he : Tile1.row ii = i := by
      apply Fin.ext
      change 7+(i.val-7) = i.val
      omega
    simpa only [he] using Tile1.entry_identity ii k
  by_cases h2 : i.val < 21
  ·
    let ii : Fin 7 := ⟨i.val-14, by omega⟩
    have he : Tile2.row ii = i := by
      apply Fin.ext
      change 14+(i.val-14) = i.val
      omega
    simpa only [he] using Tile2.entry_identity ii k
  by_cases h3 : i.val < 28
  ·
    let ii : Fin 7 := ⟨i.val-21, by omega⟩
    have he : Tile3.row ii = i := by
      apply Fin.ext
      change 21+(i.val-21) = i.val
      omega
    simpa only [he] using Tile3.entry_identity ii k
  by_cases h4 : i.val < 35
  ·
    let ii : Fin 7 := ⟨i.val-28, by omega⟩
    have he : Tile4.row ii = i := by
      apply Fin.ext
      change 28+(i.val-28) = i.val
      omega
    simpa only [he] using Tile4.entry_identity ii k
  by_cases h5 : i.val < 42
  ·
    let ii : Fin 7 := ⟨i.val-35, by omega⟩
    have he : Tile5.row ii = i := by
      apply Fin.ext
      change 35+(i.val-35) = i.val
      omega
    simpa only [he] using Tile5.entry_identity ii k
  let ii : Fin 7 := ⟨i.val-42, by omega⟩
  have he : Tile6.row ii = i := by
    apply Fin.ext
    change 42+(i.val-42) = i.val
    omega
  simpa only [he] using Tile6.entry_identity ii k
#print axioms saved_left_inverse
end RectangularH3.LowDeficit.BAND.D8LQ1353
