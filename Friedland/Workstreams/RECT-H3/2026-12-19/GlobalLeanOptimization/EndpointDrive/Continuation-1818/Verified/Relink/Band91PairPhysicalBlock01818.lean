import Band91PairPhysical2To71818
import Band91PairPhysical8To131818
import Band91PairPhysical14To191818
import Band91PairPhysical20To251818
import Band91PairPhysical26To311818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed

theorem pair_words_physical_range_2_32_1818 (k : Fin 134) (hl : 2 ≤ k.val) (hh : k.val < 32) :
    pack betaPair1818 (List.ofFn (pairRawNat1818 k)) = pairWord1818 k := by
  by_cases hb2 : k.val < 8
  · let j : Fin 6 := ⟨k.val-2,by omega⟩
    have he : pairReadLabel2_1818 j = k := by
      apply Fin.ext
      dsimp [pairReadLabel2_1818,j]
      omega
    rw [← he]
    exact pairWords2To7_1818 j
  · by_cases hb8 : k.val < 14
    · let j : Fin 6 := ⟨k.val-8,by omega⟩
      have he : pairReadLabel8_1818 j = k := by
        apply Fin.ext
        dsimp [pairReadLabel8_1818,j]
        omega
      rw [← he]
      exact pairWords8To13_1818 j
    · by_cases hb14 : k.val < 20
      · let j : Fin 6 := ⟨k.val-14,by omega⟩
        have he : pairReadLabel14_1818 j = k := by
          apply Fin.ext
          dsimp [pairReadLabel14_1818,j]
          omega
        rw [← he]
        exact pairWords14To19_1818 j
      · by_cases hb20 : k.val < 26
        · let j : Fin 6 := ⟨k.val-20,by omega⟩
          have he : pairReadLabel20_1818 j = k := by
            apply Fin.ext
            dsimp [pairReadLabel20_1818,j]
            omega
          rw [← he]
          exact pairWords20To25_1818 j
        · let j : Fin 6 := ⟨k.val-26,by omega⟩
          have he : pairReadLabel26_1818 j = k := by
            apply Fin.ext
            dsimp [pairReadLabel26_1818,j]
            omega
          rw [← he]
          exact pairWords26To31_1818 j

#print axioms pair_words_physical_range_2_32_1818
end RectangularH3.LowDeficit.BAND
