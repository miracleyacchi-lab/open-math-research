import Band91PairLiteralEq0To7_1818
import Band91PairLiteralEq8To31_1818
import Band91PairLiteralEq32To55_1818
import Band91PairLiteralEq56To79_1818
import Band91PairLiteralEq80To103_1818
import Band91PairLiteralEq104To127_1818
import Band91PairLiteralEq128To133_1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

attribute [local irreducible] pairWord1818 pairLiteralWord1818

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem pair_all_literal_eq1818 (k : Fin 134) :
    pairWord1818 k = pairLiteralWord1818 k := by
  by_cases h8 : k.val < 8
  ·
    let u : Fin 8 := ⟨k.val, h8⟩
    have hu : (⟨u.val, by have := u.isLt; omega⟩ : Fin 134) = k := Fin.ext rfl
    rw [← hu]
    exact pair_literal_eq0to7_1818 u
  ·
    by_cases h32 : k.val < 32
    ·
      let u : Fin 24 := ⟨k.val-8, by omega⟩
      have hu : (⟨8+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← hu]
      exact pair_literal_eq8to31_1818 u
    ·
      by_cases h56 : k.val < 56
      ·
        let u : Fin 24 := ⟨k.val-32, by omega⟩
        have hu : (⟨32+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
          apply Fin.ext
          dsimp [u]
          omega
        rw [← hu]
        exact pair_literal_eq32to55_1818 u
      ·
        by_cases h80 : k.val < 80
        ·
          let u : Fin 24 := ⟨k.val-56, by omega⟩
          have hu : (⟨56+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
            apply Fin.ext
            dsimp [u]
            omega
          rw [← hu]
          exact pair_literal_eq56to79_1818 u
        ·
          by_cases h104 : k.val < 104
          ·
            let u : Fin 24 := ⟨k.val-80, by omega⟩
            have hu : (⟨80+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
              apply Fin.ext
              dsimp [u]
              omega
            rw [← hu]
            exact pair_literal_eq80to103_1818 u
          ·
            by_cases h128 : k.val < 128
            ·
              let u : Fin 24 := ⟨k.val-104, by omega⟩
              have hu : (⟨104+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
                apply Fin.ext
                dsimp [u]
                omega
              rw [← hu]
              exact pair_literal_eq104to127_1818 u
            ·
              have hk134 := k.isLt
              let u : Fin 6 := ⟨k.val-128, by omega⟩
              have hu : (⟨128+u.val, by have := u.isLt; omega⟩ : Fin 134) = k := by
                apply Fin.ext
                dsimp [u]
                omega
              rw [← hu]
              exact pair_literal_eq128to133_1818 u

#print axioms pair_all_literal_eq1818
end RectangularH3.LowDeficit.BAND
