import D8MarkNormTile03771445
import D8MarkNormTile13771445
import D8MarkNormTile23771445
import D8MarkNormTile33771445
import D8MarkNormTile43771445
import D8MarkNormTile53771445
import D8MarkNormTile63771445

namespace RectangularH3.Case3aD8Gale.MarkNorm3771422
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
theorem all_normalized (i : I) (k : J) :
    (∑ j : I, (left i j : ZMod 1009) * mark377Physical1422 (markRow j) k) =
      (res i k : ZMod 1009) := by
  by_cases ht0 : i.val < 7
  ·
    let j : Fin 7 := ⟨i.val-0,by omega⟩
    have hj : Tile0.row j=i := by
      apply Fin.ext
      change 0+(i.val-0) = i.val
      omega
    simpa only [hj] using Tile0.normalized j k
  by_cases ht1 : i.val < 14
  ·
    let j : Fin 7 := ⟨i.val-7,by omega⟩
    have hj : Tile1.row j=i := by
      apply Fin.ext
      change 7+(i.val-7) = i.val
      omega
    simpa only [hj] using Tile1.normalized j k
  by_cases ht2 : i.val < 21
  ·
    let j : Fin 7 := ⟨i.val-14,by omega⟩
    have hj : Tile2.row j=i := by
      apply Fin.ext
      change 14+(i.val-14) = i.val
      omega
    simpa only [hj] using Tile2.normalized j k
  by_cases ht3 : i.val < 28
  ·
    let j : Fin 7 := ⟨i.val-21,by omega⟩
    have hj : Tile3.row j=i := by
      apply Fin.ext
      change 21+(i.val-21) = i.val
      omega
    simpa only [hj] using Tile3.normalized j k
  by_cases ht4 : i.val < 35
  ·
    let j : Fin 7 := ⟨i.val-28,by omega⟩
    have hj : Tile4.row j=i := by
      apply Fin.ext
      change 28+(i.val-28) = i.val
      omega
    simpa only [hj] using Tile4.normalized j k
  by_cases ht5 : i.val < 42
  ·
    let j : Fin 7 := ⟨i.val-35,by omega⟩
    have hj : Tile5.row j=i := by
      apply Fin.ext
      change 35+(i.val-35) = i.val
      omega
    simpa only [hj] using Tile5.normalized j k
  let j : Fin 7 := ⟨i.val-42,by omega⟩
  have hj : Tile6.row j=i := by
    apply Fin.ext
    change 42+(i.val-42) = i.val
    omega
  simpa only [hj] using Tile6.normalized j k

#print axioms all_normalized
end RectangularH3.Case3aD8Gale.MarkNorm3771422
