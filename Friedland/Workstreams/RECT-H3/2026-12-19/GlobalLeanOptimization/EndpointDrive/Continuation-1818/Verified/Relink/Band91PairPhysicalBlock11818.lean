import Band91PairPhysical32To371818
import Band91PairPhysical38To431818
import Band91PairPhysical44To491818
import Band91PairPhysical50To551818
import Band91PairPhysical56To611818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed

theorem pair_words_physical_range_32_62_1818 (k : Fin 134) (hl : 32 ≤ k.val) (hh : k.val < 62) :
    pack betaPair1818 (List.ofFn (pairRawNat1818 k)) = pairWord1818 k := by
  by_cases hb32 : k.val < 38
  · let j : Fin 6 := ⟨k.val-32,by omega⟩
    have he : pairReadLabel32_1818 j = k := by
      apply Fin.ext
      dsimp [pairReadLabel32_1818,j]
      omega
    rw [← he]
    exact pairWords32To37_1818 j
  · by_cases hb38 : k.val < 44
    · let j : Fin 6 := ⟨k.val-38,by omega⟩
      have he : pairReadLabel38_1818 j = k := by
        apply Fin.ext
        dsimp [pairReadLabel38_1818,j]
        omega
      rw [← he]
      exact pairWords38To43_1818 j
    · by_cases hb44 : k.val < 50
      · let j : Fin 6 := ⟨k.val-44,by omega⟩
        have he : pairReadLabel44_1818 j = k := by
          apply Fin.ext
          dsimp [pairReadLabel44_1818,j]
          omega
        rw [← he]
        exact pairWords44To49_1818 j
      · by_cases hb50 : k.val < 56
        · let j : Fin 6 := ⟨k.val-50,by omega⟩
          have he : pairReadLabel50_1818 j = k := by
            apply Fin.ext
            dsimp [pairReadLabel50_1818,j]
            omega
          rw [← he]
          exact pairWords50To55_1818 j
        · let j : Fin 6 := ⟨k.val-56,by omega⟩
          have he : pairReadLabel56_1818 j = k := by
            apply Fin.ext
            dsimp [pairReadLabel56_1818,j]
            omega
          rw [← he]
          exact pairWords56To61_1818 j

#print axioms pair_words_physical_range_32_62_1818
end RectangularH3.LowDeficit.BAND
