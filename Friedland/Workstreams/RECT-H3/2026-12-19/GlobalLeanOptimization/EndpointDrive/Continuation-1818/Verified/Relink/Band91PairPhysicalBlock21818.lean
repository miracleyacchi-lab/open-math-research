import Band91PairPhysical62To671818
import Band91PairPhysical68To731818
import Band91PairPhysical74To791818
import Band91PairPhysical80To851818
import Band91PairPhysical86To911818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed

theorem pair_words_physical_range_62_92_1818 (k : Fin 134) (hl : 62 ≤ k.val) (hh : k.val < 92) :
    pack betaPair1818 (List.ofFn (pairRawNat1818 k)) = pairWord1818 k := by
  by_cases hb62 : k.val < 68
  · let j : Fin 6 := ⟨k.val-62,by omega⟩
    have he : pairReadLabel62_1818 j = k := by
      apply Fin.ext
      dsimp [pairReadLabel62_1818,j]
      omega
    rw [← he]
    exact pairWords62To67_1818 j
  · by_cases hb68 : k.val < 74
    · let j : Fin 6 := ⟨k.val-68,by omega⟩
      have he : pairReadLabel68_1818 j = k := by
        apply Fin.ext
        dsimp [pairReadLabel68_1818,j]
        omega
      rw [← he]
      exact pairWords68To73_1818 j
    · by_cases hb74 : k.val < 80
      · let j : Fin 6 := ⟨k.val-74,by omega⟩
        have he : pairReadLabel74_1818 j = k := by
          apply Fin.ext
          dsimp [pairReadLabel74_1818,j]
          omega
        rw [← he]
        exact pairWords74To79_1818 j
      · by_cases hb80 : k.val < 86
        · let j : Fin 6 := ⟨k.val-80,by omega⟩
          have he : pairReadLabel80_1818 j = k := by
            apply Fin.ext
            dsimp [pairReadLabel80_1818,j]
            omega
          rw [← he]
          exact pairWords80To85_1818 j
        · let j : Fin 6 := ⟨k.val-86,by omega⟩
          have he : pairReadLabel86_1818 j = k := by
            apply Fin.ext
            dsimp [pairReadLabel86_1818,j]
            omega
          rw [← he]
          exact pairWords86To91_1818 j

#print axioms pair_words_physical_range_62_92_1818
end RectangularH3.LowDeficit.BAND
