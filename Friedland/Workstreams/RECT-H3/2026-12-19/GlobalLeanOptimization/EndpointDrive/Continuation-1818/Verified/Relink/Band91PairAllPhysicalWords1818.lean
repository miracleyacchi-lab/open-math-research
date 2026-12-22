import Band91PairPhysicalBlock01818
import Band91PairPhysicalBlock11818
import Band91PairPhysicalBlock21818
import Band91PairPhysicalBlock31818
import Band91PairPhysicalBlock41818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed

theorem all_pair_words_physical1818 (k : Fin 134) :
    pack betaPair1818 (List.ofFn (pairRawNat1818 k)) = pairWord1818 k := by
  by_cases h0 : k.val = 0
  · have hk : k = 0 := Fin.ext h0
    rw [hk]
    exact pairWord0_physical1818
  · by_cases h1 : k.val = 1
    · have hk : k = 1 := Fin.ext h1
      rw [hk]
      exact pairWord1_physical1818
    · by_cases hg0 : k.val < 32
      · exact pair_words_physical_range_2_32_1818 k (by omega) hg0
      · by_cases hg1 : k.val < 62
        · exact pair_words_physical_range_32_62_1818 k (by omega) hg1
        · by_cases hg2 : k.val < 92
          · exact pair_words_physical_range_62_92_1818 k (by omega) hg2
          · by_cases hg3 : k.val < 122
            · exact pair_words_physical_range_92_122_1818 k (by omega) hg3
            · exact pair_words_physical_range_122_134_1818 k (by omega) k.isLt

#print axioms all_pair_words_physical1818
end RectangularH3.LowDeficit.BAND
