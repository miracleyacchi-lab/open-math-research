import Band91PairNormCachedRow0_1818
import Band91PairNormCached1To8_1818
import Band91PairFirst9Rhs1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

theorem pair_first9_target_relations1818 (k : Fin 134) (hk : k.val < 9) :
    (∑ j : Fin 134, lAllPair1818 k j * pairLiteralWord1818 j) =
      pack betaPair1818 (List.ofFn (targetPairNat1818 k)) +
      1009 * pack betaPair1818 (List.ofFn (qAllPair1818 k)) := by
  have hr := pair_first9_pack_rhs1818 ⟨k.val, hk⟩
  have hre : (⟨(⟨k.val,hk⟩ : Fin 9).val, by omega⟩ : Fin 134) = k := Fin.ext rfl
  rw [hre] at hr
  have hOld : (∑ j : Fin 134, lAllPair1818 k j * pairLiteralWord1818 j) =
      pack betaPair1818 (List.ofFn (rAllPair1818 k)) +
      1009 * pack betaPair1818 (List.ofFn (qAllPair1818 k)) := by
    by_cases h0 : k.val = 0
    · have he : k = 0 := Fin.ext h0
      rw [he]
      exact pair_norm_cached_row0_1818
    · let u : Fin 8 := ⟨k.val-1, by omega⟩
      have hu : (⟨1+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← hu]
      exact pair_norm_cached1to8_1818 u
  rw [hOld, hr]

#print axioms pair_first9_target_relations1818
end RectangularH3.LowDeficit.BAND
