import CoreFanCert43W200Physical302B00
import CoreFanCert43W200Physical302B01
import CoreFanCert43W200Physical302B02
import CoreFanCert43W200Physical302B03
import CoreFanCert43W200Physical302B04
import CoreFanCert43W200Physical302B05
import CoreFanCert43W200Physical302B06
import CoreFanCert43W200Physical302B07
import CoreFanCert43W200Physical302B08
import CoreFanCert43W200Physical302B09
import CoreFanCert43W200Physical302B10
import CoreFanCert43W200Physical302B11
import CoreFanCert43W200Physical302B12
import CoreFanCert43W200Physical302B13
import CoreFanCert43W200Physical302B14
import CoreFanCert43W200Physical302B15
import CoreFanCert43W200Physical302B16

namespace RectangularH3.FortyEight.SmallWide.Certificate43W200
open Matrix
set_option maxHeartbeats 4000000 in
theorem physicalReadback286 :
    reduced.submatrix pick col = (pivotCols236.matrix : Matrix (Fin 65) (Fin 65) (ZMod 1009))ᵀ := by
  ext i j
  change reduced.submatrix pick col i j = (pivotCols236.matrix : Matrix (Fin 65) (Fin 65) (ZMod 1009)) j i
  let Q := fun v : Fin 65 => reduced.submatrix pick col v j =
    (pivotCols236.matrix : Matrix (Fin 65) (Fin 65) (ZMod 1009)) j v
  change Q i
  have hs (b : Fin 17) : i.val / 4 = b.val → Q i := by
    fin_cases b
    · intro h
      change i.val / 4 = 0 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-0,by omega⟩
      have hk : (⟨0+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_0 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 1 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-4,by omega⟩
      have hk : (⟨4+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_1 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 2 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-8,by omega⟩
      have hk : (⟨8+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_2 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 3 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-12,by omega⟩
      have hk : (⟨12+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_3 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 4 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-16,by omega⟩
      have hk : (⟨16+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_4 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 5 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-20,by omega⟩
      have hk : (⟨20+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_5 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 6 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-24,by omega⟩
      have hk : (⟨24+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_6 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 7 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-28,by omega⟩
      have hk : (⟨28+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_7 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 8 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-32,by omega⟩
      have hk : (⟨32+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_8 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 9 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-36,by omega⟩
      have hk : (⟨36+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_9 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 10 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-40,by omega⟩
      have hk : (⟨40+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_10 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 11 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-44,by omega⟩
      have hk : (⟨44+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_11 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 12 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-48,by omega⟩
      have hk : (⟨48+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_12 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 13 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-52,by omega⟩
      have hk : (⟨52+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_13 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 14 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-56,by omega⟩
      have hk : (⟨56+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_14 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 15 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-60,by omega⟩
      have hk : (⟨60+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_15 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 16 at h
      have hlt := i.isLt
      let k : Fin 1 := ⟨i.val-64,by omega⟩
      have hk : (⟨64+k.val,by have hi := k.isLt; omega⟩ : Fin 65) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_16 k j
      rw [hk] at hb
      exact hb
  exact hs ⟨i.val/4,by have h := i.isLt; omega⟩ rfl
#print axioms physicalReadback286

end RectangularH3.FortyEight.SmallWide.Certificate43W200
