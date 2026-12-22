import Band91PairPhysical122To1271818
import Band91PairPhysical128To1291818
import Band91PairPhysical130To1331818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed

theorem pair_words_physical_range_122_134_1818 (k : Fin 134) (hl : 122 ≤ k.val) (_hh : k.val < 134) :
    pack betaPair1818 (List.ofFn (pairRawNat1818 k)) = pairWord1818 k := by
  by_cases hb122 : k.val < 128
  · let j : Fin 6 := ⟨k.val-122,by omega⟩
    have he : pairReadLabel122_1818 j = k := by
      apply Fin.ext
      dsimp [pairReadLabel122_1818,j]
      omega
    rw [← he]
    exact pairWords122To127_1818 j
  · by_cases hb128 : k.val < 130
    · let j : Fin 2 := ⟨k.val-128,by omega⟩
      have he : pairReadLabel128_1818 j = k := by
        apply Fin.ext
        dsimp [pairReadLabel128_1818,j]
        omega
      rw [← he]
      exact pairWords128To129_1818 j
    · let j : Fin 4 := ⟨k.val-130,by omega⟩
      have he : pairReadLabel130_1818 j = k := by
        apply Fin.ext
        dsimp [pairReadLabel130_1818,j]
        omega
      rw [← he]
      exact pairWords130To133_1818 j

#print axioms pair_words_physical_range_122_134_1818
end RectangularH3.LowDeficit.BAND
