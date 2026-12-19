import CoreFanCert39W200Physical302B00
import CoreFanCert39W200Physical302B01
import CoreFanCert39W200Physical302B02
import CoreFanCert39W200Physical302B03
import CoreFanCert39W200Physical302B04
import CoreFanCert39W200Physical302B05
import CoreFanCert39W200Physical302B06
import CoreFanCert39W200Physical302B07
import CoreFanCert39W200Physical302B08
import CoreFanCert39W200Physical302B09
import CoreFanCert39W200Physical302B10
import CoreFanCert39W200Physical302B11
import CoreFanCert39W200Physical302B12
import CoreFanCert39W200Physical302B13
import CoreFanCert39W200Physical302B14
import CoreFanCert39W200Physical302B15
import CoreFanCert39W200Physical302B16
import CoreFanCert39W200Physical302B17
import CoreFanCert39W200Physical302B18
import CoreFanCert39W200Physical302B19
import CoreFanCert39W200Physical302B20
import CoreFanCert39W200Physical302B21
import CoreFanCert39W200Physical302B22
import CoreFanCert39W200Physical302B23
import CoreFanCert39W200Physical302B24
import CoreFanCert39W200Physical302B25
import CoreFanCert39W200Physical302B26
import CoreFanCert39W200Physical302B27
import CoreFanCert39W200Physical302B28
import CoreFanCert39W200Physical302B29
import CoreFanCert39W200Physical302B30
import CoreFanCert39W200Physical302B31
import CoreFanCert39W200Physical302B32
import CoreFanCert39W200Physical302B33
import CoreFanCert39W200Physical302B34
import CoreFanCert39W200Physical302B35
import CoreFanCert39W200Physical302B36
import CoreFanCert39W200Physical302B37

namespace RectangularH3.FortyEight.SmallWide.Certificate39W200
open Matrix
set_option maxHeartbeats 4000000 in
theorem physicalReadback286 :
    reduced.submatrix pick col = (pivotCols236.matrix : Matrix (Fin 152) (Fin 152) (ZMod 1009))ᵀ := by
  ext i j
  change reduced.submatrix pick col i j = (pivotCols236.matrix : Matrix (Fin 152) (Fin 152) (ZMod 1009)) j i
  let Q := fun v : Fin 152 => reduced.submatrix pick col v j =
    (pivotCols236.matrix : Matrix (Fin 152) (Fin 152) (ZMod 1009)) j v
  change Q i
  have hs (b : Fin 38) : i.val / 4 = b.val → Q i := by
    fin_cases b
    · intro h
      change i.val / 4 = 0 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-0,by omega⟩
      have hk : (⟨0+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_0 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 1 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-4,by omega⟩
      have hk : (⟨4+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_1 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 2 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-8,by omega⟩
      have hk : (⟨8+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_2 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 3 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-12,by omega⟩
      have hk : (⟨12+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_3 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 4 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-16,by omega⟩
      have hk : (⟨16+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_4 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 5 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-20,by omega⟩
      have hk : (⟨20+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_5 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 6 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-24,by omega⟩
      have hk : (⟨24+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_6 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 7 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-28,by omega⟩
      have hk : (⟨28+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_7 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 8 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-32,by omega⟩
      have hk : (⟨32+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_8 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 9 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-36,by omega⟩
      have hk : (⟨36+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_9 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 10 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-40,by omega⟩
      have hk : (⟨40+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_10 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 11 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-44,by omega⟩
      have hk : (⟨44+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_11 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 12 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-48,by omega⟩
      have hk : (⟨48+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_12 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 13 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-52,by omega⟩
      have hk : (⟨52+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_13 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 14 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-56,by omega⟩
      have hk : (⟨56+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_14 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 15 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-60,by omega⟩
      have hk : (⟨60+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_15 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 16 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-64,by omega⟩
      have hk : (⟨64+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_16 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 17 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-68,by omega⟩
      have hk : (⟨68+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_17 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 18 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-72,by omega⟩
      have hk : (⟨72+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_18 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 19 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-76,by omega⟩
      have hk : (⟨76+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_19 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 20 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-80,by omega⟩
      have hk : (⟨80+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_20 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 21 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-84,by omega⟩
      have hk : (⟨84+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_21 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 22 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-88,by omega⟩
      have hk : (⟨88+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_22 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 23 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-92,by omega⟩
      have hk : (⟨92+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_23 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 24 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-96,by omega⟩
      have hk : (⟨96+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_24 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 25 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-100,by omega⟩
      have hk : (⟨100+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_25 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 26 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-104,by omega⟩
      have hk : (⟨104+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_26 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 27 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-108,by omega⟩
      have hk : (⟨108+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_27 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 28 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-112,by omega⟩
      have hk : (⟨112+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_28 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 29 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-116,by omega⟩
      have hk : (⟨116+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_29 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 30 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-120,by omega⟩
      have hk : (⟨120+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_30 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 31 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-124,by omega⟩
      have hk : (⟨124+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_31 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 32 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-128,by omega⟩
      have hk : (⟨128+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_32 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 33 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-132,by omega⟩
      have hk : (⟨132+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_33 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 34 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-136,by omega⟩
      have hk : (⟨136+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_34 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 35 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-140,by omega⟩
      have hk : (⟨140+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_35 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 36 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-144,by omega⟩
      have hk : (⟨144+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_36 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 4 = 37 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-148,by omega⟩
      have hk : (⟨148+k.val,by have hi := k.isLt; omega⟩ : Fin 152) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_37 k j
      rw [hk] at hb
      exact hb
  exact hs ⟨i.val/4,by have h := i.isLt; omega⟩ rfl
#print axioms physicalReadback286

end RectangularH3.FortyEight.SmallWide.Certificate39W200
