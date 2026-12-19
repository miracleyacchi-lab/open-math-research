import CoreFanCert36W200Physical302B00
import CoreFanCert36W200Physical302B01
import CoreFanCert36W200Physical302B02
import CoreFanCert36W200Physical302B03
import CoreFanCert36W200Physical302B04
import CoreFanCert36W200Physical302B05
import CoreFanCert36W200Physical302B06
import CoreFanCert36W200Physical302B07

namespace RectangularH3.FortyEight.SmallWide.Certificate36W200
open Matrix
set_option maxHeartbeats 4000000 in
theorem physicalReadback286 :
    reduced.submatrix pick col = (pivotCols236.matrix : Matrix (Fin 57) (Fin 57) (ZMod 1009))ᵀ := by
  ext i j
  change reduced.submatrix pick col i j = (pivotCols236.matrix : Matrix (Fin 57) (Fin 57) (ZMod 1009)) j i
  let Q := fun v : Fin 57 => reduced.submatrix pick col v j =
    (pivotCols236.matrix : Matrix (Fin 57) (Fin 57) (ZMod 1009)) j v
  change Q i
  have hs (b : Fin 8) : i.val / 8 = b.val → Q i := by
    fin_cases b
    · intro h
      change i.val / 8 = 0 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-0,by omega⟩
      have hk : (⟨0+k.val,by have hi := k.isLt; omega⟩ : Fin 57) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_0 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 1 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-8,by omega⟩
      have hk : (⟨8+k.val,by have hi := k.isLt; omega⟩ : Fin 57) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_1 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 2 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-16,by omega⟩
      have hk : (⟨16+k.val,by have hi := k.isLt; omega⟩ : Fin 57) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_2 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 3 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-24,by omega⟩
      have hk : (⟨24+k.val,by have hi := k.isLt; omega⟩ : Fin 57) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_3 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 4 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-32,by omega⟩
      have hk : (⟨32+k.val,by have hi := k.isLt; omega⟩ : Fin 57) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_4 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 5 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-40,by omega⟩
      have hk : (⟨40+k.val,by have hi := k.isLt; omega⟩ : Fin 57) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_5 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 6 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-48,by omega⟩
      have hk : (⟨48+k.val,by have hi := k.isLt; omega⟩ : Fin 57) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_6 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 7 at h
      have hlt := i.isLt
      let k : Fin 1 := ⟨i.val-56,by omega⟩
      have hk : (⟨56+k.val,by have hi := k.isLt; omega⟩ : Fin 57) = i := Fin.ext (by dsimp [k]; omega)
      have hb := physicalBlock302_7 k j
      rw [hk] at hb
      exact hb
  exact hs ⟨i.val/8,by have h := i.isLt; omega⟩ rfl
#print axioms physicalReadback286

end RectangularH3.FortyEight.SmallWide.Certificate36W200
