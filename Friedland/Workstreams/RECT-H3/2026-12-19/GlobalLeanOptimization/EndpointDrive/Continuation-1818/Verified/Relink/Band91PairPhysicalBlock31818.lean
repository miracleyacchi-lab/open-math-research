import Band91PairPhysical92To971818
import Band91PairPhysical98To1031818
import Band91PairPhysical104To1091818
import Band91PairPhysical110To1151818
import Band91PairPhysical116To1211818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed

theorem pair_words_physical_range_92_122_1818 (k : Fin 134) (hl : 92 ≤ k.val) (hh : k.val < 122) :
    pack betaPair1818 (List.ofFn (pairRawNat1818 k)) = pairWord1818 k := by
  by_cases hb92 : k.val < 98
  · let j : Fin 6 := ⟨k.val-92,by omega⟩
    have he : pairReadLabel92_1818 j = k := by
      apply Fin.ext
      dsimp [pairReadLabel92_1818,j]
      omega
    rw [← he]
    exact pairWords92To97_1818 j
  · by_cases hb98 : k.val < 104
    · let j : Fin 6 := ⟨k.val-98,by omega⟩
      have he : pairReadLabel98_1818 j = k := by
        apply Fin.ext
        dsimp [pairReadLabel98_1818,j]
        omega
      rw [← he]
      exact pairWords98To103_1818 j
    · by_cases hb104 : k.val < 110
      · let j : Fin 6 := ⟨k.val-104,by omega⟩
        have he : pairReadLabel104_1818 j = k := by
          apply Fin.ext
          dsimp [pairReadLabel104_1818,j]
          omega
        rw [← he]
        exact pairWords104To109_1818 j
      · by_cases hb110 : k.val < 116
        · let j : Fin 6 := ⟨k.val-110,by omega⟩
          have he : pairReadLabel110_1818 j = k := by
            apply Fin.ext
            dsimp [pairReadLabel110_1818,j]
            omega
          rw [← he]
          exact pairWords110To115_1818 j
        · let j : Fin 6 := ⟨k.val-116,by omega⟩
          have he : pairReadLabel116_1818 j = k := by
            apply Fin.ext
            dsimp [pairReadLabel116_1818,j]
            omega
          rw [← he]
          exact pairWords116To121_1818 j

#print axioms pair_words_physical_range_92_122_1818
end RectangularH3.LowDeficit.BAND
