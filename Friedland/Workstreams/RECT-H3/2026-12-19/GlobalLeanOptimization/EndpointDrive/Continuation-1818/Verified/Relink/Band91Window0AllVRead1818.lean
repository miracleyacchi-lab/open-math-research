import Band91Window0VRead1To61818
import Band91Window0VRead7To121818
import Band91Window0VRead13To181818
import Band91Window0VRead19To241818
import Band91Window0VRead25To301818
import Band91Window0VRead31To341818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

theorem window0_allVWords1818 (k : Fin 35) :
    pack betaWindow01818 (List.ofFn (window0VNat1818 k)) = win0VWord1818 k := by
  by_cases h0 : k.val = 0
  · have hk : k = 0 := Fin.ext h0
    rw [hk]
    exact window0_firstVWord_physical1818
  · by_cases hb1 : k.val < 7
    · let u : Fin 6 := ⟨k.val-1,by omega⟩
      have he : (⟨1+u.val,by have := u.isLt; omega⟩ : Fin 35) = k := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← he]
      exact window0_vread1To6_1818 u
    · by_cases hb7 : k.val < 13
      · let u : Fin 6 := ⟨k.val-7,by omega⟩
        have he : (⟨7+u.val,by have := u.isLt; omega⟩ : Fin 35) = k := by
          apply Fin.ext
          dsimp [u]
          omega
        rw [← he]
        exact window0_vread7To12_1818 u
      · by_cases hb13 : k.val < 19
        · let u : Fin 6 := ⟨k.val-13,by omega⟩
          have he : (⟨13+u.val,by have := u.isLt; omega⟩ : Fin 35) = k := by
            apply Fin.ext
            dsimp [u]
            omega
          rw [← he]
          exact window0_vread13To18_1818 u
        · by_cases hb19 : k.val < 25
          · let u : Fin 6 := ⟨k.val-19,by omega⟩
            have he : (⟨19+u.val,by have := u.isLt; omega⟩ : Fin 35) = k := by
              apply Fin.ext
              dsimp [u]
              omega
            rw [← he]
            exact window0_vread19To24_1818 u
          · by_cases hb25 : k.val < 31
            · let u : Fin 6 := ⟨k.val-25,by omega⟩
              have he : (⟨25+u.val,by have := u.isLt; omega⟩ : Fin 35) = k := by
                apply Fin.ext
                dsimp [u]
                omega
              rw [← he]
              exact window0_vread25To30_1818 u
            · let u : Fin 4 := ⟨k.val-31,by omega⟩
              have he : (⟨31+u.val,by have := u.isLt; omega⟩ : Fin 35) = k := by
                apply Fin.ext
                dsimp [u]
                omega
              rw [← he]
              exact window0_vread31To34_1818 u

theorem window0_row0_physical_exact1818 (j : Fin 33) :
    (∑ k : Fin 35, armPhysical1818 donor91win0 0 k * window0VPhysical1818 k j) =
      (win0Row0R1818 0 j : ZMod 1009) :=
  window0_row0_physical_of_Vwords1818 window0_allVWords1818 j

#print axioms window0_allVWords1818
#print axioms window0_row0_physical_exact1818
end RectangularH3.LowDeficit.BAND
