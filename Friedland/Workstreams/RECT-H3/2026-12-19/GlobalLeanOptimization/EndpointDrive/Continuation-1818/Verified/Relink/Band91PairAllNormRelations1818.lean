import Band91PairFirst9TargetRelations1818
import Band91PairTargetNorm9To32_1818
import Band91PairTargetNorm33To56_1818
import Band91PairTargetNorm57To80_1818
import Band91PairTargetNorm81To104_1818
import Band91PairTargetNorm105To128_1818
import Band91PairTargetNorm129To133_1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

theorem pair_all_target_relations1818 (k : Fin 134) :
    (∑ j : Fin 134, lAllPair1818 k j * pairLiteralWord1818 j) = pack betaPair1818 (List.ofFn (targetPairNat1818 k)) + 1009 * pack betaPair1818 (List.ofFn (qAllPair1818 k)) := by
  by_cases h9 : k.val < 9
  · exact pair_first9_target_relations1818 k h9
  ·
    by_cases h33 : k.val < 33
    ·
      let u : Fin 24 := ⟨k.val-9, by omega⟩
      have hu : (⟨9+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← hu]
      exact pair_target_norm9to32_1818 u
    ·
      by_cases h57 : k.val < 57
      ·
        let u : Fin 24 := ⟨k.val-33, by omega⟩
        have hu : (⟨33+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
          apply Fin.ext
          dsimp [u]
          omega
        rw [← hu]
        exact pair_target_norm33to56_1818 u
      ·
        by_cases h81 : k.val < 81
        ·
          let u : Fin 24 := ⟨k.val-57, by omega⟩
          have hu : (⟨57+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
            apply Fin.ext
            dsimp [u]
            omega
          rw [← hu]
          exact pair_target_norm57to80_1818 u
        ·
          by_cases h105 : k.val < 105
          ·
            let u : Fin 24 := ⟨k.val-81, by omega⟩
            have hu : (⟨81+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
              apply Fin.ext
              dsimp [u]
              omega
            rw [← hu]
            exact pair_target_norm81to104_1818 u
          ·
            by_cases h129 : k.val < 129
            ·
              let u : Fin 24 := ⟨k.val-105, by omega⟩
              have hu : (⟨105+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
                apply Fin.ext
                dsimp [u]
                omega
              rw [← hu]
              exact pair_target_norm105to128_1818 u
            ·
              have hk134 := k.isLt
              let u : Fin 5 := ⟨k.val-129, by omega⟩
              have hu : (⟨129+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
                apply Fin.ext
                dsimp [u]
                omega
              rw [← hu]
              exact pair_target_norm129to133_1818 u

#print axioms pair_all_target_relations1818
end RectangularH3.LowDeficit.BAND
