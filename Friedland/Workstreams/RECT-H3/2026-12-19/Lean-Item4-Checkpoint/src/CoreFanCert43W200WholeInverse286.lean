import CoreFanCert43W200Inverse286B00
import CoreFanCert43W200Inverse286B01
import CoreFanCert43W200Inverse286B02
import CoreFanCert43W200Inverse286B03
import CoreFanCert43W200Inverse286B04
import CoreFanCert43W200Inverse286B05
import CoreFanCert43W200Inverse286B06
import CoreFanCert43W200Inverse286B07
import CoreFanCert43W200Inverse286B08

namespace RectangularH3.FortyEight.SmallWide.Certificate43W200

set_option maxHeartbeats 4000000 in
theorem wholeInverse286 (i j : Fin 65) :
    corePackedRowsDot233 65 inverseRows236 pivotCols236 i.val j.val =
      if i=j then 1 else 0 := by
  have hv : (i.val = j.val) ↔ i=j := Fin.val_inj
  have heq : (if i = j then (1:ℕ) else 0) = (if i.val = j.val then 1 else 0) := by
    by_cases h : i=j <;> simp [hv,h]
  rw [heq]
  let Q := fun v : ℕ => corePackedRowsDot233 65 inverseRows236 pivotCols236 v j.val =
      if v=j.val then 1 else 0
  change Q i.val
  have hs (b : Fin 9) : i.val / 8 = b.val → Q i.val := by
    fin_cases b
    · intro h
      change i.val / 8 = 0 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-0,by omega⟩
      have hk : 0+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_0 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 1 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-8,by omega⟩
      have hk : 8+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_1 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 2 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-16,by omega⟩
      have hk : 16+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_2 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 3 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-24,by omega⟩
      have hk : 24+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_3 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 4 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-32,by omega⟩
      have hk : 32+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_4 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 5 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-40,by omega⟩
      have hk : 40+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_5 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 6 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-48,by omega⟩
      have hk : 48+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_6 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 7 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-56,by omega⟩
      have hk : 56+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_7 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 8 at h
      have hlt := i.isLt
      let k : Fin 1 := ⟨i.val-64,by omega⟩
      have hk : 64+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_8 k j
      rw [hk] at hb
      exact hb
  exact hs ⟨i.val/8, by have h := i.isLt; omega⟩ rfl
#print axioms wholeInverse286

end RectangularH3.FortyEight.SmallWide.Certificate43W200
